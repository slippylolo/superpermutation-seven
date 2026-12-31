import Raised
import SevenPlus.Sprint
namespace Seven.PositiveBridge.High

def direct (c : WholeGate.Code) :=
  Sprint.payable c && c.excess == 0 && saves c &&
    decide ((137:Int)*c.unit + c.cap < (c.unit:Int)*(c.rows+1) + c.total + c.score)

def lowTest (cs : List WholeGate.Code) : Bool :=
  walk (Sole.stored plain) 142 27 (book cs) 27 0 true 0 0 0 [] && cs.all direct
end Seven.PositiveBridge.High
