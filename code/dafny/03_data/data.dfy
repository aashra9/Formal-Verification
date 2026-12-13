// Data: sequences, maps, algebraic datatypes, and lemmas.
// Run: dafny verify code/dafny/03_data/data.dfy

lemma AppendLength<T>(xs: seq<T>, ys: seq<T>)
  ensures |xs + ys| == |xs| + |ys|
{}

function Count(m: map<nat, nat>, k: nat): nat {
  if k in m then m[k] else 0
}

method RemoveZero(m: map<nat, nat>) returns (r: map<nat, nat>)
  ensures forall k :: k in r ==> r[k] != 0
  ensures forall k :: k in m && m[k] != 0 ==> k in r && r[k] == m[k]
{
  r := map k | k in m && m[k] != 0 :: m[k];
}

datatype Tree = Leaf | Node(left: Tree, value: int, right: Tree)

function Size(t: Tree): nat
  decreases t
{
  match t
  case Leaf => 0
  case Node(l, _, r) => 1 + Size(l) + Size(r)
}

function Mirror(t: Tree): Tree
  decreases t
{
  match t
  case Leaf => Leaf
  case Node(l, v, r) => Node(Mirror(r), v, Mirror(l))
}

lemma SizeMirror(t: Tree)
  ensures Size(Mirror(t)) == Size(t)
  decreases t
{
  match t
  case Leaf =>
  case Node(l, _, r) =>
    SizeMirror(l);
    SizeMirror(r);
}

function Union(s: set<int>, t: set<int>): set<int> {
  s + t
}

lemma UnionComm(s: set<int>, t: set<int>)
  ensures Union(s, t) == Union(t, s)
{}
