import Mathlib.Tactic
import PhiGenesis.H10.IncidenceForest

/-!
# The cycle space of a finite indexed multigraph

An edge-indexed undirected multigraph is allowed to have loops and parallel
edges. Its GF(2) incidence map sends an edge coefficient vector to its
vertex-degree-parity vector. The kernel is the graph's cycle space.

A finite multigraph is a forest precisely when this cycle space is trivial:
a nonzero kernel vector is the indicator of a nonempty Eulerian edge
subgraph, i.e. a nonempty union of cycles. This formulation retains the
edge indices, so a loop and a pair of parallel edges are not collapsed
as they would be in a simple-graph quotient.
-/

namespace PhiGenesis.H10

variable {V E : Type*}
variable [DecidableEq V]
variable [Fintype E] [DecidableEq E]

/-- A nonempty finite edge set is Eulerian when every vertex has even
incidence degree. In characteristic two this is exactly a zero boundary
edge set. -/
def IsEulerianEdgeSet (source target : E → V) (F : Finset E) : Prop :=
  F.Nonempty ∧
    ∀ v : V, incidenceDegreeParity source target F v = 0

/-- The GF(2) cycle space of the indexed multigraph: edge coefficient
vectors whose incidence boundary vanishes. -/
def incidenceCycleSpace (source target : E → V) :=
  { c : E → ZMod 2 //
      (∑ e : E, c e • incidenceColumn source target e) = 0 }

/-- A finite indexed multigraph is acyclic when its GF(2) cycle space
contains only the zero edge vector. This is the cycle-space formulation
of the classical forest condition for multigraphs. -/
def IsIncidenceAcyclic (source target : E → V) : Prop :=
  Subsingleton (incidenceCycleSpace source target)

/-- A coefficient vector in the cycle space is equivalent to its
nonzero support, viewed as a finite Eulerian edge set. -/
theorem incidenceCycleSpace_nontrivial_iff_eulerianEdgeSet
    (source target : E → V) :
    (∃ c : incidenceCycleSpace source target, c.1 ≠ 0) ↔
      ∃ F : Finset E, IsEulerianEdgeSet source target F := by
  constructor
  · rintro ⟨c, hc⟩
    let F : Finset E := Finset.univ.filter fun e => c.1 e ≠ 0
    have hcoeff : c.1 = edgeIndicator F := by
      simpa [F] using coefficient_eq_edgeIndicator c.1
    have hsome : ∃ e : E, c.1 e ≠ 0 := by
      by_contra h
      apply hc
      funext e
      by_contra he
      exact h ⟨e, he⟩
    obtain ⟨e, he⟩ := hsome
    have hF : F.Nonempty := by
      refine ⟨e, ?_⟩
      simp [F, he]
    refine ⟨F, hF, ?_⟩
    intro v
    have hpoint := congrFun c.2 v
    rw [hcoeff, incidenceCombination_edgeIndicator] at hpoint
    exact hpoint
  · rintro ⟨F, hF, hEven⟩
    refine ⟨⟨edgeIndicator F, ?_⟩, ?_⟩
    · rw [incidenceCombination_edgeIndicator]
      funext v
      exact hEven v
    · intro hzero
      obtain ⟨e, he⟩ := hF
      have hnonzero : edgeIndicator F e ≠ 0 := by
        simp [edgeIndicator, he]
      exact hnonzero (congrFun hzero e)

/-- The incidence columns are linearly independent exactly when the
multigraph cycle space is trivial. -/
theorem incidenceColumns_linearIndependent_iff_cycleSpace_subsingleton
    (source target : E → V) :
    LinearIndependent (ZMod 2) (incidenceColumn source target) ↔
      Subsingleton (incidenceCycleSpace source target) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨?_⟩
    intro a b
    apply Subtype.ext
    have hdiff :
        (∑ e : E, (a.1 e - b.1 e) • incidenceColumn source target e) = 0 := by
      calc
        (∑ e : E, (a.1 e - b.1 e) • incidenceColumn source target e)
            = (∑ e : E, a.1 e • incidenceColumn source target e) -
                (∑ e : E, b.1 e • incidenceColumn source target e) := by
                  rw [← Finset.sum_sub_distrib]
                  simp only [sub_smul]
        _ = 0 := by rw [a.2, b.2]; simp
    have hzero := h (fun e => a.1 e - b.1 e) hdiff
    funext e
    exact sub_eq_zero.mp (congrFun hzero e)
  · intro h c hc
    have hEq :
        (⟨c, hc⟩ : incidenceCycleSpace source target) =
          (⟨0, by simp⟩ : incidenceCycleSpace source target) :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val hEq

/-- The odd-degree criterion already used by the incidence-forest
development is equivalent to the classical zero-cycle-space criterion. -/
theorem incidenceForest_iff_cycleSpace_trivial
    (source target : E → V) :
    IsIncidenceForest source target ↔
      IsIncidenceAcyclic source target := by
  exact
    (incidenceColumns_linearIndependent_iff_forest source target).symm.trans
      (incidenceColumns_linearIndependent_iff_cycleSpace_subsingleton source target)

/-- Equivalently, a finite indexed multigraph is acyclic exactly when it
has no nonempty Eulerian edge subgraph. The formulation detects loops and
two-edge cycles from parallel edges. -/
theorem incidenceAcyclic_iff_no_eulerianEdgeSet
    (source target : E → V) :
    IsIncidenceAcyclic source target ↔
      ¬ ∃ F : Finset E, IsEulerianEdgeSet source target F := by
  rw [← incidenceCycleSpace_nontrivial_iff_eulerianEdgeSet]
  constructor
  · intro h ⟨c, hc⟩
    have hEq :
        c = (⟨0, by simp⟩ : incidenceCycleSpace source target) :=
      Subsingleton.elim _ _
    exact hc (congrArg Subtype.val hEq)
  · intro h
    refine ⟨?_⟩
    intro c d
    have hc : c.1 = 0 := by
      by_contra hne
      exact h ⟨c, hne⟩
    have hd : d.1 = 0 := by
      by_contra hne
      exact h ⟨d, hne⟩
    apply Subtype.ext
    exact hc.trans hd.symm

end PhiGenesis.H10
