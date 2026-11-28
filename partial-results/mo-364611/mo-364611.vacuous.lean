import OMAStatements.S_mo_364611
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_364611.main := by
  refine ⟨Empty, Empty, inferInstance, inferInstance, id, inferInstance, inferInstance,
    inferInstance, Topology.IsQuotientMap.id, inferInstance, ?_, fun y => y.elim⟩
  exact { toT0Space := inferInstance, completely_regular := fun x => x.elim }
