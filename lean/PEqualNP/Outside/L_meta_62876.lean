import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62876

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩
    ],
    output := 21 }

end PEqualNP.Outside.L_meta_62876

theorem PEqualNP.Outside.L_meta_62876 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787971 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_62876.ckt, ?_, by decide, by decide, ?_⟩
  · intro gate membership
    simp only [PEqualNP.Outside.L_meta_62876.ckt, List.mem_cons, List.not_mem_nil,
      or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
