import IK.EmitReplace
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile

def signature : Flag Bool → Word
 | .start => [false,false,false]
 | .active => [false,false,true]
 | .spent => [false,true,false]
 | .done => [false,true,true]
 | .sample => [true,false,false]
 | .bit i b => true::false::true::b::ones i
 | .val u b => [true,true,u,b]

def label : A → Word
 | .pub (.slot d) => false::false::false::ones d
 | .pub (.dead d) => false::false::true::ones d
 | .pub (.pay d b) => false::true::false::b::ones d
 | .pub (.bit i b) => false::true::true::b::ones i
 | .mark a => true::false::signature a
 | .old p => true::true::label p
def coord : Rank.D → Word
 | .inl a => false::label a
 | .inr (u,v) => [true,u,v]
def tag : Rank.Tag → Word
 | .any => [false,false]
 | .first => [false,true]
 | .last => [true,false]
 | .step => [true,true]
def task (j : Rank.Task) := pair (tag j.1) (pair (tag j.2.1) (stream j.2.2 coord))
def col : Rank.T → Word
 | .inl a => false::label a
 | .inr u => [true,u]
def job (j : Rank.Job) := pair (tag j.1) (stream j.2 col)

def ident {α} (c : α → Word) : Var α → Word
 | .data a => false::false::c a
 | .bit i v => false::true::v::ones i
 | .level i => true::false::ones i
 | .cost i => true::true::ones i
end IK.Emit
