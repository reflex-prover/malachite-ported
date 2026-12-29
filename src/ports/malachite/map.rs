//! [port, T5] Upstream's `BTreeMap` and `BTreeSet`, as vectors of entries with distinct keys. The core looks up, inserts,
//! removes and sums; no decision reads the order of the entries.
use vstd::prelude::*;
use super::types::*;

verus! {

pub struct VecMap<K, V> {
    pub entries: Vec<(K, V)>,
}

/// No key is there twice.
pub open spec fn keyed<K, V>(e: Seq<(K, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < e.len() && 0 <= j < e.len() && i != j ==> (#[trigger] e[i]).0 != (#[trigger] e[j]).0
}

/// Where the key is (-1 if nowhere).
pub open spec fn find<K, V>(e: Seq<(K, V)>, k: K) -> int
    decreases e.len(),
{
    if e.len() == 0 { -1 } else if e.last().0 == k { e.len() - 1 } else { find(e.drop_last(), k) }
}

/// What the map holds for the key.
pub open spec fn at<K, V>(e: Seq<(K, V)>, k: K) -> Option<V> {
    if find(e, k) >= 0 { Some(e[find(e, k)].1) } else { None }
}

pub proof fn lemma_find<K, V>(e: Seq<(K, V)>, k: K)
    ensures
        -1 <= find(e, k) < e.len(),
        find(e, k) >= 0 ==> e[find(e, k)].0 == k,
        find(e, k) < 0 ==> forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).0 != k,
    decreases e.len(),
{
    if e.len() > 0 && e.last().0 != k {
        lemma_find(e.drop_last(), k);
        assert forall|i: int| 0 <= i < e.len() && find(e, k) < 0 implies (#[trigger] e[i]).0 != k by {
            if i < e.len() - 1 { assert(e.drop_last()[i] == e[i]); }
        }
    }
}

/// An entry with the key is the entry `find` gives.
pub proof fn lemma_at<K, V>(e: Seq<(K, V)>, i: int)
    requires keyed(e), 0 <= i < e.len(),
    ensures find(e, e[i].0) == i, at(e, e[i].0) == Some(e[i].1),
{
    lemma_find(e, e[i].0);
}

pub proof fn lemma_push<K, V>(e: Seq<(K, V)>, k: K, v: V)
    requires keyed(e), at(e, k) is None,
    ensures keyed(e.push((k, v))), forall|q: K| #[trigger] at(e.push((k, v)), q) == (if q == k { Some(v) } else { at(e, q) }),
{
    let e2 = e.push((k, v));
    lemma_find(e, k);
    assert forall|q: K| #[trigger] at(e2, q) == (if q == k { Some(v) } else { at(e, q) }) by {
        lemma_find(e, q);
        assert(e2.drop_last() =~= e);
    }
}

pub proof fn lemma_update<K, V>(e: Seq<(K, V)>, i: int, v: V)
    requires keyed(e), 0 <= i < e.len(),
    ensures
        keyed(e.update(i, (e[i].0, v))),
        forall|q: K| #[trigger] at(e.update(i, (e[i].0, v)), q) == (if q == e[i].0 { Some(v) } else { at(e, q) }),
{
    let e2 = e.update(i, (e[i].0, v));
    assert(keyed(e2)) by {
        assert forall|a: int, b: int| 0 <= a < e2.len() && 0 <= b < e2.len() && a != b implies (#[trigger] e2[a]).0 != (#[trigger] e2[b]).0 by {
            assert(e[a].0 != e[b].0);
        }
    }
    assert forall|q: K| #[trigger] at(e2, q) == (if q == e[i].0 { Some(v) } else { at(e, q) }) by {
        lemma_find(e, q);
        lemma_find(e2, q);
        if q == e[i].0 {
            lemma_at(e2, i);
        } else if find(e, q) >= 0 {
            let j = find(e, q);
            assert(e2[j] == e[j]);
            lemma_at(e2, j);
        } else if find(e2, q) >= 0 {
            assert(e[find(e2, q)].0 == q);
        }
    }
}

impl<K: Leaf, V> VecMap<K, V> {
    pub open spec fn wf(&self) -> bool { keyed(self.entries@) }

    pub open spec fn spec_get(&self, k: K) -> Option<V> { at(self.entries@, k) }

    pub fn new() -> (r: Self)
        ensures r.wf(), r.entries@.len() == 0, forall|k: K| (#[trigger] r.spec_get(k)) is None,
    { VecMap { entries: Vec::new() } }

    /// The index of the key.
    pub fn position(&self, k: &K) -> (r: Option<usize>)
        requires self.wf(),
        ensures match r {
            Some(i) => i < self.entries@.len() && self.entries@[i as int].0 == *k && find(self.entries@, *k) == i
                && self.spec_get(*k) == Some(self.entries@[i as int].1),
            None => self.spec_get(*k) is None,
        },
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant self.wf(), 0 <= i <= self.entries@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.entries@[j]).0 != *k,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0.eq(k) {
                proof { lemma_at(self.entries@, i as int); }
                return Some(i);
            }
            i += 1;
        }
        proof { lemma_find(self.entries@, *k); }
        None
    }

    pub fn get(&self, k: &K) -> (r: Option<&V>)
        requires self.wf(),
        ensures match r { Some(v) => self.spec_get(*k) == Some(*v), None => self.spec_get(*k) is None },
    {
        match self.position(k) { Some(i) => Some(&self.entries[i].1), None => None }
    }

    /// `insert`: replaces what the key held.
    pub fn insert(&mut self, k: K, v: V)
        requires old(self).wf(),
        ensures self.wf(), forall|q: K| #[trigger] self.spec_get(q) == (if q == k { Some(v) } else { old(self).spec_get(q) }),
    {
        match self.position(&k) {
            Some(i) => {
                proof { lemma_update(self.entries@, i as int, v); }
                self.entries.set(i, (k, v));
            },
            None => {
                proof { lemma_push(self.entries@, k, v); }
                self.entries.push((k, v));
            },
        }
    }

    /// Takes the key's entry out (`remove`), whose place the last entry takes.
    pub fn remove(&mut self, k: &K) -> (r: Option<V>)
        requires old(self).wf(),
        ensures self.wf(), r == old(self).spec_get(*k), forall|q: K| #[trigger] self.spec_get(q) == (if q == *k { None } else { old(self).spec_get(q) }),
            r is None ==> self.entries@ == old(self).entries@,
            r is Some ==> self.entries@.len() == old(self).entries@.len() - 1,
    {
        match self.position(k) {
            Some(i) => {
                let ghost e = self.entries@;
                let kv = self.entries.swap_remove(i);
                proof {
                    let e2 = self.entries@;
                    let n = e.len() - 1;
                    assert forall|a: int| 0 <= a < e2.len() implies #[trigger] e2[a] == (if a == i { e[n] } else { e[a] }) by {}
                    assert(keyed(e2)) by {
                        assert forall|a: int, b: int| 0 <= a < e2.len() && 0 <= b < e2.len() && a != b implies (#[trigger] e2[a]).0 != (#[trigger] e2[b]).0 by {
                            let a1 = if a == i { n } else { a };
                            let b1 = if b == i { n } else { b };
                            assert(e[a1].0 != e[b1].0);
                        }
                    }
                    assert forall|q: K| #[trigger] self.spec_get(q) == (if q == *k { None } else { old(self).spec_get(q) }) by {
                        lemma_find(e, q);
                        lemma_find(e2, q);
                        if find(e2, q) >= 0 {
                            let a = find(e2, q);
                            let a1 = if a == i { n } else { a };
                            assert(e2[a] == e[a1]);
                            assert(e[a1].0 != e[i as int].0);
                            lemma_at(e, a1);
                        } else if q != *k && find(e, q) >= 0 {
                            let a1 = find(e, q);
                            let a = if a1 == n { i as int } else { a1 };
                            assert(e2[a] == e[a1]);
                        }
                    }
                }
                Some(kv.1)
            },
            None => None,
        }
    }
}

pub struct VecSet<K> {
    pub items: Vec<K>,
}

impl<K: Leaf> VecSet<K> {
    pub open spec fn has(&self, k: K) -> bool { self.items@.contains(k) }

    pub fn new() -> (r: Self)
        ensures r.items@.len() == 0, forall|k: K| !#[trigger] r.has(k),
    { VecSet { items: Vec::new() } }

    pub fn contains(&self, k: &K) -> (b: bool)
        ensures b == self.has(*k),
    {
        let mut i: usize = 0;
        while i < self.items.len()
            invariant 0 <= i <= self.items@.len(), forall|j: int| 0 <= j < i ==> self.items@[j] != *k,
            decreases self.items@.len() - i,
        {
            if self.items[i].eq(k) {
                assert(self.items@[i as int] == *k);
                return true;
            }
            i += 1;
        }
        false
    }

    /// `true` if the set did not have it.
    pub fn insert(&mut self, k: K) -> (b: bool)
        ensures b == !old(self).has(k), forall|q: K| #[trigger] self.has(q) == (q == k || old(self).has(q)),
    {
        if self.contains(&k) { return false; }
        let ghost s = self.items@;
        self.items.push(k);
        proof {
            assert forall|q: K| #[trigger] self.has(q) == (q == k || old(self).has(q)) by {
                assert(self.items@[s.len() as int] == k);
                if s.contains(q) { let i = choose|i: int| 0 <= i < s.len() && s[i] == q; assert(self.items@[i] == q); }
                if self.items@.contains(q) { let i = choose|i: int| 0 <= i < self.items@.len() && self.items@[i] == q; if i < s.len() { assert(s[i] == q); } }
            }
        }
        true
    }
}

} // verus!
