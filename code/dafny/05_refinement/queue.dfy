// Refinement: an abstract FIFO specification and a class implementation.
// Run: dafny verify code/dafny/05_refinement/queue.dfy

datatype Fifo = Fifo(contents: seq<int>)

function Push(f: Fifo, x: int): Fifo {
  Fifo(f.contents + [x])
}

function Pop(f: Fifo): (int, Fifo)
  requires |f.contents| > 0
{
  (f.contents[0], Fifo(f.contents[1..]))
}

lemma PushThenPopEmpty(x: int)
  ensures var (y, g) := Pop(Push(Fifo([]), x));
          y == x && g == Fifo([])
{}

class Queue {
  var contents: seq<int>

  constructor()
    ensures contents == []
  {
    contents := [];
  }

  method Enqueue(x: int)
    modifies this
    ensures contents == old(contents) + [x]
  {
    contents := contents + [x];
  }

  method Dequeue() returns (x: int)
    requires |contents| > 0
    modifies this
    ensures contents == old(contents)[1..]
    ensures x == old(contents)[0]
  {
    x := contents[0];
    contents := contents[1..];
  }
}
