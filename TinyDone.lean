import DuetBook
import PagesDuetRun00

import PagesDuetRun01

import PagesDuetRun02

import PagesDuetRun03

import PagesDuetRun04

import PagesDuetRun05

import PagesDuetRun06

import DuetPages
import PairArms
import DuetBase
import CrossDone

section

namespace Seven.PositiveBridge.Second

theorem routesOK : book.all (tests PairPay.check x.groups decoder) = true := by
  simp only [book,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨route0, route1, route2, route3, route4, route5, route6, route7, route8, route9, route10, route11, route12, route13, route14, route15, route16, route17, route18, route19, route20, route21, route22, route23, route24, route25⟩

end Seven.PositiveBridge.Second

end

section

namespace Seven.PositiveBridge.Second

theorem pathCert (d : Triple) (ok : PairPay.check d = true) :
    ArmAndRoute d := by
  intro j a fixed desc
  exact ⟨fun _ good one two => PairPay.stringOK d ok fixed desc good one two,
    fun _ _ valid one => PairPay.armsOK d ok fixed desc valid one⟩

end Seven.PositiveBridge.Second

end

section

namespace Seven.PositiveBridge.Second

theorem paidGroups : PaidGroups x.groups :=
  paidIfPaths routesOK pathCert

end Seven.PositiveBridge.Second

end

section

namespace Seven.PositiveBridge
theorem tinyVerified : TinyTests := tinyOnPayment Second.paidGroups

theorem smallNonpositive (q : Config) (raw : q.cost ≤ 137)
    (effective : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : j ∈ q.ws) (small : cycleCost j ≤ 21) : Cuts.gain j ≤ 0 := by
  by_cases pos : 0 < Cuts.gain j
  · exact (noTiny tinyVerified q raw effective mem small pos).elim
  · omega

theorem noPositiveOnLarger (dense : DenseTests) (sparse : SparseTests) :
    Reflection.NoPositive := noPositive tinyVerified dense sparse
end Seven.PositiveBridge

end
