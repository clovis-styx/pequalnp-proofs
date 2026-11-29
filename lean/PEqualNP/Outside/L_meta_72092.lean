import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72092

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 17]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 20]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 21]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩
    ],
    output := 26 }

end PEqualNP.Outside.L_meta_72092

theorem PEqualNP.Outside.L_meta_72092 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 17 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609894 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_72092.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_72092.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · decide +kernel
