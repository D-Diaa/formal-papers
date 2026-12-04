module

public import PaperLib.KnotTheory.RandomDiagram.PatternSharpness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.RibbonGraph.Contraction
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.KnotTheory.PDCode.ChordDiagram

/-!
# Exponential Growth Constant and Supermultiplicativity of Planar Knot Diagram Ensembles

This module establishes the elementary enumerative bounds and Fekete growth-constant asymptotics for
Chapman's general (`\mathrm{gen}`) and diagrammatically reduced (`\mathrm{red}`) rooted
`1`-component planar knot diagram ensembles `ChapmanDiagram mode n`:
* spanning-tree contraction encoding of every rooted isomorphism class in `ChapmanDiagram mode n`
  by two noncrossing involutions (tree and cotree chords) together with half-edge over/under bits,
  bounding `Nat.card (ChapmanDiagram mode n) ≤ (2 ^ 20) ^ n` via Catalan numbers;
* exact minimal period `2 * n` of the directed strand-traversal permutation `componentPerm` on
  `1`-component diagrams, deterministic recovery of rooted connected-sum summands from `2 * b`
  strand steps starting at the host root, and supermultiplicativity
  `Nat.card (ChapmanDiagram mode a) * Nat.card (ChapmanDiagram mode b) ≤
    Nat.card (ChapmanDiagram mode (a + b))`;
* the Fekete exponential growth constant `chapmanGrowthConstant mode ∈ [1, 2 ^ 20]`, satisfying the
  universal upper bound `(Nat.card (ChapmanDiagram mode n) : ℝ) ≤ chapmanGrowthConstant mode ^ n`
  and the asymptotic Fekete lower bound `μ₀ ^ n ≤ K * (Nat.card (ChapmanDiagram mode n) : ℝ)` for
  every `0 < μ₀ < chapmanGrowthConstant mode`.

## Main declarations

* `TauCeti.PDCode.card_chapmanDiagram_le_pow`: exponential upper bound `(2 ^ 20) ^ n` on
  `Nat.card (ChapmanDiagram mode n)`.
* `TauCeti.PDCode.card_chapmanDiagram_mul_le`: supermultiplicativity of
  `Nat.card (ChapmanDiagram mode ·)`.
* `TauCeti.PDCode.chapmanGrowthConstant`, `TauCeti.PDCode.one_le_chapmanGrowthConstant`,
  `TauCeti.PDCode.chapmanGrowthConstant_le`,
  `TauCeti.PDCode.card_chapmanDiagram_le_chapmanGrowthConstant_pow`,
  `TauCeti.PDCode.exists_pow_le_mul_card_chapmanDiagram`: Fekete growth constant and two-sided
  exponential bounds.
-/

public section

open scoped Finset

namespace TauCeti.PDCode

open Equiv Equiv.Perm

section ExponentialUpperBound

private theorem card_involutive_isNoncrossingMatching_le (m : ℕ) :
    Nat.card {σ : Perm (Fin m) // Function.Involutive σ ∧ σ.IsNoncrossingMatching} ≤ 4 ^ m := by
  classical
  let toNC : {σ : Perm (Fin m) // Function.Involutive σ ∧ σ.IsNoncrossingMatching} →
      NoncrossingPartition (Finset.univ : Finset (Fin m)) :=
    fun ⟨σ, hinv, hnc⟩ ↦
      ⟨Finpartition.ofSetoid (Perm.SameCycle.setoid σ), hinv.isNoncrossingMatching_iff.mp hnc⟩
  have hinj : Function.Injective toNC := by
    rintro ⟨σ₁, hinv₁, _⟩ ⟨σ₂, hinv₂, _⟩ heq
    have hpart : Finpartition.ofSetoid (Perm.SameCycle.setoid σ₁) =
        Finpartition.ofSetoid (Perm.SameCycle.setoid σ₂) :=
      congrArg Subtype.val heq
    have hrel (x y : Fin m) : (x = y ∨ x = σ₁ y) ↔ (x = y ∨ x = σ₂ y) := by
      have hmem : y ∈ (Finpartition.ofSetoid (Perm.SameCycle.setoid σ₁)).part x ↔
          y ∈ (Finpartition.ofSetoid (Perm.SameCycle.setoid σ₂)).part x := by
        rw [hpart]
      rw [Finpartition.mem_part_ofSetoid_iff_rel, Finpartition.mem_part_ofSetoid_iff_rel] at hmem
      exact ((hinv₁.sameCycle_iff (x := x) (y := y)).symm.trans hmem).trans
        (hinv₂.sameCycle_iff (x := x) (y := y))
    apply Subtype.ext
    apply Perm.ext
    intro x
    have h1 := (hrel (σ₁ x) x).mp (.inr rfl)
    have h2 := (hrel (σ₂ x) x).mpr (.inr rfl)
    rcases h1 with hx1 | hx1
    · rcases h2 with hx2 | hx2
      · exact hx1.trans hx2.symm
      · exact hx2.symm
    · exact hx1
  have : Fintype {σ : Perm (Fin m) // Function.Involutive σ ∧ σ.IsNoncrossingMatching} :=
    Fintype.ofFinite _
  calc Nat.card {σ : Perm (Fin m) // Function.Involutive σ ∧ σ.IsNoncrossingMatching}
      = Fintype.card {σ : Perm (Fin m) // Function.Involutive σ ∧ σ.IsNoncrossingMatching} :=
        Nat.card_eq_fintype_card
    _ ≤ Fintype.card (NoncrossingPartition (Finset.univ : Finset (Fin m))) :=
        Fintype.card_le_of_injective toNC hinj
    _ = catalan (Finset.univ : Finset (Fin m)).card :=
        NoncrossingPartition.card_eq_catalan _
    _ = catalan m := by rw [Finset.card_fin]
    _ = m.centralBinom / (m + 1) := catalan_eq_centralBinom_div m
    _ ≤ m.centralBinom := Nat.div_le_self _ _
    _ ≤ 4 ^ m := Nat.centralBinom_le_four_pow m

private theorem two_mul_orbitCount_add_card_support {d : ℕ} (σ : Perm (Fin d))
    (hσ : Function.Involutive σ) : 2 * orbitCount σ + σ.support.card = 2 * d := by
  have hsq : σ ^ 2 = 1 := Equiv.ext fun x ↦ by simp [sq, hσ x]
  have hct := σ.cycleType_of_pow_prime_eq_one hsq
  have hsum := σ.sum_cycleType
  rw [hct, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hle : σ.support.card ≤ d := by simpa using σ.support.card_le_univ
  rw [σ.orbitCount_eq_card_parts_partition, σ.card_parts_partition, hct, Multiset.card_replicate,
    Fintype.card_fin]
  omega

private theorem exists_rooted_contraction_equiv {n : ℕ} (hn : 1 ≤ n) (D : PDCode n)
    (rD : Fin (4 * n)) (c : SpanningTreeContraction D.crossingRotation D.edgePair.val) :
    ∃ e : Fin (4 * n) ≃ Fin (4 * n),
      e rD = ⟨0, by omega⟩ ∧ e.permCongr c.rotation = finRotate (4 * n) := by
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e', he'⟩ :
      ∃ e' : Fin (4 * n) ≃ Fin (4 * n), e'.permCongr c.rotation = finRotate (4 * n) :=
    (Fintype.card_fin (4 * n)).ndrec
      (motive := fun m ↦ ∃ e' : Fin (4 * n) ≃ Fin m, e'.permCongr c.rotation = finRotate m)
      (exists_equiv_permCongr_eq_finRotate (σ := c.rotation) c.orbitCount_rotation)
  have hsc : c.rotation.SameCycle rD (e'.symm ⟨0, by omega⟩) :=
    orbitCount_le_one_iff.mp (by rw [c.orbitCount_rotation]) _ _
  obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
  refine ⟨(c.rotation ^ t).trans e', ?_, ?_⟩
  · change e' ((c.rotation ^ t) rD) = ⟨0, by omega⟩
    rw [ht, e'.apply_symm_apply]
  · ext y
    rw [Equiv.permCongr_apply, ← he', Equiv.permCongr_apply]
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply]
    congr 1
    have hcomm : (c.rotation ^ t * c.rotation) ((c.rotation ^ t)⁻¹ (e'.symm y)) =
        (c.rotation * c.rotation ^ t) ((c.rotation ^ t)⁻¹ (e'.symm y)) := by
      rw [Commute.self_pow c.rotation t]
    have happ : ∀ g : Perm (Fin (4 * n)), (c.rotation ^ t).symm (e'.symm y) =
        (c.rotation ^ t)⁻¹ (e'.symm y) := fun _ ↦ rfl
    rw [happ c.rotation]
    simpa [Perm.mul_apply] using hcomm

private theorem treeMatching_involutive_and_noncrossing {n : ℕ} (hn : 1 ≤ n) (D : PDCode n)
    (c : SpanningTreeContraction D.crossingRotation D.edgePair.val)
    (e : Fin (4 * n) ≃ Fin (4 * n)) (he : e.permCongr c.rotation = finRotate (4 * n)) :
    Function.Involutive (e.permCongr (D.edgePair.val * c.matching)) ∧
      (e.permCongr (D.edgePair.val * c.matching)).IsNoncrossingMatching := by
  classical
  let α := D.edgePair.val
  have hα : Function.Involutive α := D.edgePair.prop.involutive
  let τ : Perm (Fin (4 * n)) := α * c.matching
  have hτ_apply (x : Fin (4 * n)) : τ x = if c.matching x = x then α x else x := by
    split_ifs with hx
    · simp [τ, hx]
    · simp [τ, α, (c.matching_apply_eq_or x).resolve_left hx, hα x]
  have hcm_α {x : Fin (4 * n)} (hx : c.matching x = x) : c.matching (α x) = α x :=
    (c.matching_apply_eq_or (α x)).resolve_right fun h ↦ by
      rw [hα x] at h
      have := congrArg c.matching h
      rw [c.involutive_matching, hx] at this
      exact D.edgePair.prop.apply_ne x this
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    by_cases hx : c.matching x = x
    · rw [show τ x = α x by simp [hτ_apply, hx],
        show τ (α x) = α (α x) by simp [hτ_apply, hcm_α hx], hα x]
    · have h1 : τ x = x := by simp [hτ_apply, hx]
      rw [h1, h1]
  have hμ_inv : Function.Involutive (e.permCongr τ) := fun j ↦ by
    simp [hτ_inv (e.symm j)]
  have horb_sum : orbitCount c.matching + orbitCount τ = 6 * n := by
    have hm := two_mul_orbitCount_add_card_support c.matching c.involutive_matching
    have ht := two_mul_orbitCount_add_card_support τ hτ_inv
    have hiff (x : Fin (4 * n)) : x ∈ τ.support ↔ x ∉ c.matching.support := by
      rw [mem_support, mem_support, not_not, hτ_apply]
      split_ifs with hx
      · exact ⟨fun _ ↦ hx, fun _ ↦ D.edgePair.prop.apply_ne x⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩
    have hsupp : c.matching.support.card + τ.support.card = 4 * n := by
      rw [show τ.support = Finset.univ \ c.matching.support by ext x; simp [hiff], add_comm]
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ c.matching.support)
    omega
  have horb_cm : orbitCount c.matching = 3 * n - 1 := by
    have h := c.orbitCount_matching
    rw [D.orbitCount_edgePair, D.orbitCount_crossingRotation] at h
    omega
  have : NeZero (4 * n) := ⟨by omega⟩
  refine ⟨hμ_inv, (isNoncrossingMatching_iff_orbitCount_finRotate_mul hμ_inv).mpr ?_⟩
  have hrot : orbitCount (finRotate (4 * n) * e.permCongr τ) = n := by
    rw [orbitCount_mul_comm, ← he, ← Equiv.permCongr_mul, orbitCount_permCongr]
    have hmul : τ * c.rotation = D.crossingRotation := c.mul_matching_mul_rotation hα
    rw [hmul, D.orbitCount_crossingRotation]
  have hedge : involutionEdgeCount (e.permCongr τ) = n - 1 := by
    rw [involutionEdgeCount_permCongr, involutionEdgeCount_def, Fintype.card_fin]
    omega
  omega

private theorem isRootedDiagramIso_of_contraction_eq {n : ℕ}
    {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    (hcl : D₁.crossinglessComponentCount = D₂.crossinglessComponentCount)
    (c₁ : SpanningTreeContraction D₁.crossingRotation D₁.edgePair.val)
    (c₂ : SpanningTreeContraction D₂.crossingRotation D₂.edgePair.val)
    (e₁ e₂ : Fin (4 * n) ≃ Fin (4 * n))
    (hr₁ : e₁ r₁ = e₂ r₂)
    (hrot₁ : e₁.permCongr c₁.rotation = finRotate (4 * n))
    (hrot₂ : e₂.permCongr c₂.rotation = finRotate (4 * n))
    (htree : e₁.permCongr (D₁.edgePair.val * c₁.matching) =
      e₂.permCongr (D₂.edgePair.val * c₂.matching))
    (hcotree : e₁.permCongr c₁.matching = e₂.permCongr c₂.matching)
    (hover : (fun j ↦ D₁.halfEdgeIsOver (e₁.symm j)) =
      (fun j ↦ D₂.halfEdgeIsOver (e₂.symm j))) :
    IsRootedDiagramIso D₁ r₁ D₂ r₂ (e₁.trans e₂.symm) := by
  let ψ : Perm (Fin (4 * n)) := e₁.trans e₂.symm
  have hrot_conj : e₁.permCongr D₁.crossingRotation = e₂.permCongr D₂.crossingRotation := by
    rw [← c₁.mul_matching_mul_rotation D₁.edgePair.prop.involutive,
      ← c₂.mul_matching_mul_rotation D₂.edgePair.prop.involutive,
      Equiv.permCongr_mul e₁ (D₁.edgePair.val * c₁.matching) c₁.rotation,
      Equiv.permCongr_mul e₂ (D₂.edgePair.val * c₂.matching) c₂.rotation,
      htree, hrot₁, hrot₂]
  have hedge_conj : e₁.permCongr D₁.edgePair.val = e₂.permCongr D₂.edgePair.val := by
    have hm1 : (D₁.edgePair.val * c₁.matching) * c₁.matching = D₁.edgePair.val := by
      rw [mul_assoc, show c₁.matching * c₁.matching = 1 from Equiv.ext c₁.involutive_matching,
        mul_one]
    have hm2 : (D₂.edgePair.val * c₂.matching) * c₂.matching = D₂.edgePair.val := by
      rw [mul_assoc, show c₂.matching * c₂.matching = 1 from Equiv.ext c₂.involutive_matching,
        mul_one]
    rw [← hm1, ← hm2,
      Equiv.permCongr_mul e₁ (D₁.edgePair.val * c₁.matching) c₁.matching,
      Equiv.permCongr_mul e₂ (D₂.edgePair.val * c₂.matching) c₂.matching,
      htree, hcotree]
  rw [isRootedDiagramIso_iff, isDiagramIso_iff]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hcl⟩, ?_⟩
  · change e₂.symm (e₁ (D₁.crossingRotation h)) = D₂.crossingRotation (e₂.symm (e₁ h))
    have hp := congrArg (fun g : Perm (Fin (4 * n)) ↦ g (e₁ h)) hrot_conj
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hp
    exact e₂.injective (by simpa using hp)
  · change e₂.symm (e₁ (D₁.edgePair.val h)) = D₂.edgePair.val (e₂.symm (e₁ h))
    have hp := congrArg (fun g : Perm (Fin (4 * n)) ↦ g (e₁ h)) hedge_conj
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hp
    exact e₂.injective (by simpa using hp)
  · change D₂.halfEdgeIsOver (e₂.symm (e₁ h)) = D₁.halfEdgeIsOver h
    have ho := congrFun hover (e₁ h)
    simpa using ho.symm
  · change e₂.symm (e₁ r₁) = r₂
    rw [hr₁, e₂.symm_apply_apply]

/-- **Exponential upper bound on rooted planar `1`-component knot diagrams**: for every ensemble
`mode ∈ {.gen, .red}` and every `n : ℕ`, `Nat.card (ChapmanDiagram mode n) ≤ (2 ^ 20) ^ n`. -/
theorem card_chapmanDiagram_le_pow (mode : DiagramMode) (n : ℕ) :
    Nat.card (ChapmanDiagram mode n) ≤ (2 ^ 20) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : ¬ Nonempty (ChapmanDiagram mode 0) := by
      rw [nonempty_chapmanDiagram_iff]
      cases mode <;> simp
    have : IsEmpty (ChapmanDiagram mode 0) := not_nonempty_iff.mp hemp
    simp
  let NCM := {σ : Perm (Fin (4 * n)) // Function.Involutive σ ∧ σ.IsNoncrossingMatching}
  let Code := (NCM × NCM) × (Fin (4 * n) → Bool)
  have hcode : ∀ C : ChapmanDiagram mode n,
      ∃ x : LabelledRootedDiagram mode n,
        ∃ c : SpanningTreeContraction x.1.1.crossingRotation x.1.1.edgePair.val,
          ∃ e : Fin (4 * n) ≃ Fin (4 * n),
            toChapmanDiagram mode n x = C ∧
              e x.1.2 = ⟨0, by omega⟩ ∧
              e.permCongr c.rotation = finRotate (4 * n) := by
    intro C
    let x := Quotient.out C
    have hxC : toChapmanDiagram mode n x = C := by
      rw [toChapmanDiagram_def]
      exact Quotient.out_eq C
    have hcc : x.1.1.crossingComponentCount = 1 :=
      ((x.1.1.componentCount_eq_one_iff_of_pos hn).mp x.2.2.2.1).1
    have hconn : x.1.1.toPermutationTriple.IsConnected :=
      isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc
    obtain ⟨c⟩ := x.1.1.nonempty_spanningTreeContraction hconn
    obtain ⟨e, he0, herot⟩ := exists_rooted_contraction_equiv hn x.1.1 x.1.2 c
    exact ⟨x, c, e, hxC, he0, herot⟩
  let encode : ChapmanDiagram mode n → Code := fun C ↦
    let x := (hcode C).choose
    let c := (hcode C).choose_spec.choose
    let e := (hcode C).choose_spec.choose_spec.choose
    let hspec := (hcode C).choose_spec.choose_spec.choose_spec
    have hcc : x.1.1.crossingComponentCount = 1 :=
      ((x.1.1.componentCount_eq_one_iff_of_pos hn).mp x.2.2.2.1).1
    have hconn : x.1.1.toPermutationTriple.IsConnected :=
      isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc
    have htree := treeMatching_involutive_and_noncrossing hn x.1.1 c e hspec.2.2
    have hcotree_inv : Function.Involutive (e.permCongr c.matching) := fun j ↦ by
      simp [c.involutive_matching (e.symm j)]
    have hcotree_nc : (e.permCongr c.matching).IsNoncrossingMatching :=
      (x.1.1.isPlanar_iff_isNoncrossingMatching hconn c e hspec.2.2).mp x.2.2.1
    ((⟨e.permCongr (x.1.1.edgePair.val * c.matching), htree⟩,
      ⟨e.permCongr c.matching, hcotree_inv, hcotree_nc⟩),
      fun j ↦ x.1.1.halfEdgeIsOver (e.symm j))
  have hinj : Function.Injective encode := by
    intro C₁ C₂ heq
    have hs₁ := (hcode C₁).choose_spec.choose_spec.choose_spec
    have hs₂ := (hcode C₂).choose_spec.choose_spec.choose_spec
    have hcl₁ : (hcode C₁).choose.1.1.crossinglessComponentCount = 0 :=
      (((hcode C₁).choose.1.1.componentCount_eq_one_iff_of_pos hn).mp
        (hcode C₁).choose.2.2.2.1).2
    have hcl₂ : (hcode C₂).choose.1.1.crossinglessComponentCount = 0 :=
      (((hcode C₂).choose.1.1.componentCount_eq_one_iff_of_pos hn).mp
        (hcode C₂).choose.2.2.2.1).2
    have hψ := isRootedDiagramIso_of_contraction_eq (hcl₁.trans hcl₂.symm)
      (hcode C₁).choose_spec.choose (hcode C₂).choose_spec.choose
      (hcode C₁).choose_spec.choose_spec.choose (hcode C₂).choose_spec.choose_spec.choose
      (hs₁.2.1.trans hs₂.2.1.symm) hs₁.2.2 hs₂.2.2
      (congrArg (fun z : Code ↦ z.1.1.1) heq)
      (congrArg (fun z : Code ↦ z.1.2.1) heq)
      (congrArg Prod.snd heq)
    rw [← hs₁.1, ← hs₂.1, toChapmanDiagram_eq_iff, rootedIso_iff]
    exact ⟨_, hψ⟩
  have : Fintype Code := Fintype.ofFinite Code
  calc Nat.card (ChapmanDiagram mode n)
      = Fintype.card (ChapmanDiagram mode n) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective encode hinj
    _ = Nat.card Code := Nat.card_eq_fintype_card.symm
    _ = (Nat.card NCM * Nat.card NCM) * 2 ^ (4 * n) := by
        dsimp only [Code]
        rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
          Fintype.card_bool, Nat.card_fin]
    _ ≤ (4 ^ (4 * n) * 4 ^ (4 * n)) * 2 ^ (4 * n) :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul (card_involutive_isNoncrossingMatching_le (4 * n))
            (card_involutive_isNoncrossingMatching_le (4 * n)))
    _ = (2 ^ 20) ^ n := by
        have h4 : 4 ^ (4 * n) = (2 ^ 8) ^ n := by
          calc 4 ^ (4 * n) = (2 ^ 2) ^ (4 * n) := by norm_num
            _ = 2 ^ (2 * (4 * n)) := (pow_mul 2 2 (4 * n)).symm
            _ = 2 ^ (8 * n) := by ring_nf
            _ = (2 ^ 8) ^ n := pow_mul 2 8 n
        have h2 : 2 ^ (4 * n) = (2 ^ 4) ^ n := pow_mul 2 4 n
        rw [h4, h2, ← mul_pow, ← mul_pow]
        norm_num

end ExponentialUpperBound

section Supermultiplicativity

private theorem perm_apply_inv_self {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x
  rw [mul_inv_cancel, Perm.one_apply]

private theorem edgePair_componentPerm_eq_inv {b : ℕ} (B : PDCode b) (y : Fin (4 * b)) :
    B.edgePair.val (B.componentPerm y) = B.componentPerm⁻¹ (B.edgePair.val y) := by
  have h1 : B.edgePair.val⁻¹ = B.edgePair.val :=
    inv_eq_iff_mul_eq_one.mpr (Perm.ext B.edgePair.prop.involutive)
  have h2 : B.crossingTurn⁻¹ = B.crossingTurn := by
    refine inv_eq_iff_mul_eq_one.mpr (Perm.ext fun z ↦ ?_)
    conv_lhs => rw [Perm.mul_apply, ← B.crossing_crossingIndex_slotIndex z]
    rw [B.crossingTurn_apply_crossing, B.crossingTurn_apply_crossing,
      show ∀ s : Fin 4, s + 2 + 2 = s by decide, B.crossing_crossingIndex_slotIndex, Perm.one_apply]
  have hinv_cp : B.componentPerm⁻¹ = B.edgePair.val * B.crossingTurn := by
    rw [B.componentPerm_def, mul_inv_rev, h1, h2]
  rw [hinv_cp, B.componentPerm_def]
  change B.edgePair.val (B.crossingTurn (B.edgePair.val y)) =
    B.edgePair.val (B.crossingTurn (B.edgePair.val y))
  rfl

private theorem sameCycle_componentPerm_edgePair_iff {b : ℕ} (B : PDCode b) (u v : Fin (4 * b)) :
    B.componentPerm.SameCycle (B.edgePair.val u) (B.edgePair.val v) ↔
      B.componentPerm.SameCycle u v := by
  have hstep : ∀ (m : ℤ) (w : Fin (4 * b)),
      B.edgePair.val ((B.componentPerm ^ m) w) = (B.componentPerm ^ (-m)) (B.edgePair.val w) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, edgePair_componentPerm_eq_inv, ih,
        show -((1 : ℤ) + k) = -1 + -k by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
    | pred k ih =>
      intro w
      rw [show (-↑k - 1 : ℤ) = -1 + -↑k by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
      have h1 := edgePair_componentPerm_eq_inv B
        (B.componentPerm⁻¹ ((B.componentPerm ^ (-(k : ℤ))) w))
      rw [perm_apply_inv_self] at h1
      have h2 := congrArg B.componentPerm h1
      rw [perm_apply_inv_self] at h2
      rw [← h2, ih, neg_neg, show -(-1 + -(k : ℤ)) = 1 + k by omega, zpow_one_add, Perm.mul_apply]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, B.edgePair.val.injective ?_⟩
    rw [hstep, neg_neg, hm]
  · rintro ⟨m, rfl⟩
    exact ⟨-m, (hstep m u).symm⟩

private theorem minimalPeriod_componentPerm {b : ℕ} (B : PDCode b)
    (hcc : B.crossingComponentCount = 1) (x : Fin (4 * b)) :
    Function.minimalPeriod (⇑B.componentPerm) x = 2 * b := by
  classical
  have hmp := MulAction.minimalPeriod_eq_card B.componentPerm x
  change Function.minimalPeriod (B.componentPerm • ·) x = 2 * b
  rw [hmp]
  let S₁ : Finset (Fin (4 * b)) := Finset.univ.filter fun z ↦ B.componentPerm.SameCycle x z
  let S₂ : Finset (Fin (4 * b)) :=
    Finset.univ.filter fun z ↦ B.componentPerm.SameCycle (B.edgePair.val x) z
  have horb : Fintype.card (MulAction.orbit (Subgroup.zpowers B.componentPerm) x) = S₁.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        invFun := fun z ↦ ⟨z.1, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · obtain ⟨g, hg⟩ := z.2
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
      change (g : Perm (Fin (4 * b))) x = z.1 at hg
      rw [← hm] at hg
      exact ⟨m, hg⟩
    · obtain ⟨_, m, hm⟩ := Finset.mem_filter.mp z.2
      exact ⟨⟨B.componentPerm ^ m, Subgroup.zpow_mem_zpowers _ m⟩, hm⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    exact B.not_sameCycle_componentPerm_edgePair x (h1.trans h2.symm)
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext z
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases B.sameCycle_componentPerm_or_edgePair hcc z x with h1 | h2
    · exact .inl h1.symm
    · exact .inr h2.symm
  have himg : S₂ = S₁.image B.edgePair.val := by
    ext z
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨B.edgePair.val z, ?_, B.edgePair.apply_apply z⟩
      exact (sameCycle_componentPerm_edgePair_iff B x (B.edgePair.val z)).mp
        (by simpa [B.edgePair.apply_apply] using hz)
    · rintro ⟨w, hw, rfl⟩
      exact (sameCycle_componentPerm_edgePair_iff B x w).mpr hw
  have hcard_eq : S₂.card = S₁.card := by
    rw [himg, Finset.card_image_of_injective _ B.edgePair.val.injective]
  have htot : S₁.card + S₂.card = 4 * b := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_fin]
  rw [horb]
  omega

private theorem splice_edgePair_inr_root {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) :
    (B.splice rB A rA).edgePair.val (spliceEquiv B A (.inr rA)) = spliceEquiv B A (.inl rB) := by
  have hspl := isSplicedEquiv_splice B rB A rA
  rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hrB : rB ≠ B.edgePair.val rB := (B.edgePair.apply_ne rB).symm
  simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrB]

private theorem splice_edgePair_inl_edgePair_root {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) :
    (B.splice rB A rA).edgePair.val (spliceEquiv B A (.inl (B.edgePair.val rB))) =
      spliceEquiv B A (.inr (A.edgePair.val rA)) := by
  have hspl := isSplicedEquiv_splice B rB A rA
  rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hrA : rA ≠ A.edgePair.val rA := (A.edgePair.apply_ne rA).symm
  simp [Perm.mul_apply, B.edgePair.apply_apply, Equiv.swap_apply_of_ne_of_ne, hrA.symm]

private theorem splice_edgePair_inl_internal {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) {x : Fin (4 * b)} (hx1 : x ≠ rB)
    (hx2 : x ≠ B.edgePair.val rB) :
    (B.splice rB A rA).edgePair.val (spliceEquiv B A (.inl x)) =
      spliceEquiv B A (.inl (B.edgePair.val x)) := by
  have hspl := isSplicedEquiv_splice B rB A rA
  rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hy1 : B.edgePair.val x ≠ rB := fun h ↦ hx2 (by rw [← h, B.edgePair.apply_apply])
  have hy2 : B.edgePair.val x ≠ B.edgePair.val rB := fun h ↦ hx1 (B.edgePair.val.injective h)
  simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hy1, hy2]

private theorem splice_edgePair_inr_internal {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) {y : Fin (4 * a)} (hy1 : y ≠ rA)
    (hy2 : y ≠ A.edgePair.val rA) :
    (B.splice rB A rA).edgePair.val (spliceEquiv B A (.inr y)) =
      spliceEquiv B A (.inr (A.edgePair.val y)) := by
  have hspl := isSplicedEquiv_splice B rB A rA
  rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hz1 : A.edgePair.val y ≠ rA := fun h ↦ hy2 (by rw [← h, A.edgePair.apply_apply])
  have hz2 : A.edgePair.val y ≠ A.edgePair.val rA := fun h ↦ hy1 (A.edgePair.val.injective h)
  simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hz1, hz2]

private theorem splice_crossingTurn_inl {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) (x : Fin (4 * b)) :
    (B.splice rB A rA).crossingTurn (spliceEquiv B A (.inl x)) =
      spliceEquiv B A (.inl (B.crossingTurn x)) := by
  have hspl := isSplicedEquiv_splice B rB A rA
  have hrot1 (z : Fin (4 * b)) :
      (B.splice rB A rA).crossingRotation (spliceEquiv B A (.inl z)) =
        spliceEquiv B A (.inl (B.crossingRotation z)) := by
    rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
      Sum.map_inl]
  rw [← (B.splice rB A rA).crossingRotation_sq, sq, Perm.mul_apply, hrot1, hrot1,
    ← Perm.mul_apply, ← sq, B.crossingRotation_sq]

private theorem splice_componentPerm_pow_root {b a : ℕ} (B : PDCode b)
    (rB : Fin (4 * b)) (hB_cc : B.crossingComponentCount = 1) (A : PDCode a) (rA : Fin (4 * a)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 * b →
      ((B.splice rB A rA).componentPerm ^ j) (spliceEquiv B A (.inr rA)) =
        spliceEquiv B A (.inl ((B.componentPerm ^ j) (B.edgePair.val rB))) := by
  have hmp := minimalPeriod_componentPerm B hB_cc (B.edgePair.val rB)
  intro j hj1 hj2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction t with
  | zero =>
    simp only [pow_one, componentPerm_def, Perm.mul_apply,
      splice_edgePair_inr_root, splice_crossingTurn_inl, B.edgePair.apply_apply]
  | succ t ih =>
    have ht_le : t + 1 ≤ 2 * b := by omega
    have ht_lt : t + 1 < 2 * b := by omega
    rw [pow_succ', Perm.mul_apply, ih (by omega) ht_le]
    let x := (B.componentPerm ^ (t + 1)) (B.edgePair.val rB)
    have hx_ne_rB : x ≠ rB := fun heq ↦ by
      have hsc : B.componentPerm.SameCycle (B.edgePair.val rB) x :=
        ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
      exact B.not_sameCycle_componentPerm_edgePair rB (heq ▸ hsc).symm
    have hx_ne_pair : x ≠ B.edgePair.val rB := fun heq ↦ by
      have hper : Function.IsPeriodicPt (⇑B.componentPerm) (t + 1) (B.edgePair.val rB) := by
        change (⇑B.componentPerm)^[t + 1] (B.edgePair.val rB) = B.edgePair.val rB
        rwa [← Equiv.Perm.coe_pow]
      have hle := hper.minimalPeriod_le (by omega : 0 < t + 1)
      omega
    rw [componentPerm_def, Perm.mul_apply,
      splice_edgePair_inl_internal B rB A rA hx_ne_rB hx_ne_pair,
      splice_crossingTurn_inl, ← Perm.mul_apply, ← B.componentPerm_def]
    dsimp only [x]
    rw [← Perm.mul_apply, ← pow_succ']

private theorem splice_componentPerm_two_mul_root {b a : ℕ} (hb : 1 ≤ b) (B : PDCode b)
    (rB : Fin (4 * b)) (hB_cc : B.crossingComponentCount = 1) (A : PDCode a) (rA : Fin (4 * a)) :
    ((B.splice rB A rA).componentPerm ^ (2 * b)) (spliceEquiv B A (.inr rA)) =
      spliceEquiv B A (.inl (B.edgePair.val rB)) := by
  rw [splice_componentPerm_pow_root B rB hB_cc A rA (2 * b) (by omega) le_rfl]
  have hmp := minimalPeriod_componentPerm B hB_cc (B.edgePair.val rB)
  have hiter : (⇑B.componentPerm)^[2 * b] (B.edgePair.val rB) = B.edgePair.val rB := by
    rw [← hmp]
    exact Function.iterate_minimalPeriod
  rw [← Equiv.Perm.coe_pow] at hiter
  exact congrArg (fun z ↦ spliceEquiv B A (.inl z)) hiter

private theorem splice_halfEdgeIsOver_inl {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) (x : Fin (4 * b)) :
    (B.splice rB A rA).halfEdgeIsOver (spliceEquiv B A (.inl x)) = B.halfEdgeIsOver x := by
  conv_lhs => rw [← B.crossing_crossingIndex_slotIndex x]
  conv_rhs => rw [← B.crossing_crossingIndex_slotIndex x]
  have hcr : spliceEquiv B A (.inl (B.crossing (B.crossingIndex x) (B.slotIndex x))) =
      (B.splice rB A rA).crossing (Fin.castAdd a (B.crossingIndex x)) (B.slotIndex x) := by
    rw [spliceEquiv_inl_crossing, crossing_apply, splice_halfEdge, Perm.one_apply]
  rw [hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
    splice_overPair, Fin.addCases_left]

private theorem splice_halfEdgeIsOver_inr {b a : ℕ} (B : PDCode b) (rB : Fin (4 * b))
    (A : PDCode a) (rA : Fin (4 * a)) (y : Fin (4 * a)) :
    (B.splice rB A rA).halfEdgeIsOver (spliceEquiv B A (.inr y)) = A.halfEdgeIsOver y := by
  conv_lhs => rw [← A.crossing_crossingIndex_slotIndex y]
  conv_rhs => rw [← A.crossing_crossingIndex_slotIndex y]
  have hcr : spliceEquiv B A (.inr (A.crossing (A.crossingIndex y) (A.slotIndex y))) =
      (B.splice rB A rA).crossing (Fin.natAdd b (A.crossingIndex y)) (A.slotIndex y) := by
    rw [spliceEquiv_inr_crossing, crossing_apply, splice_halfEdge, Perm.one_apply]
  rw [hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
    splice_overPair, Fin.addCases_right]

private theorem rootedIso_of_splice_iso {b a : ℕ} (hb : 1 ≤ b)
    {B B' : PDCode b} {rB rB' : Fin (4 * b)} {A A' : PDCode a} {rA rA' : Fin (4 * a)}
    (hB_cc : B.crossingComponentCount = 1) (hB'_cc : B'.crossingComponentCount = 1)
    (hB_cl : B.crossinglessComponentCount = B'.crossinglessComponentCount)
    (hA_cl : A.crossinglessComponentCount = A'.crossinglessComponentCount)
    {ψ : Perm (Fin (4 * (b + a)))}
    (hψ : IsRootedDiagramIso (B.splice rB A rA) (spliceEquiv B A (.inr rA))
      (B'.splice rB' A' rA') (spliceEquiv B' A' (.inr rA')) ψ) :
    RootedIso (B, rB) (B', rB') ∧ RootedIso (A, rA) (A', rA') := by
  classical
  set D := B.splice rB A rA
  set D' := B'.splice rB' A' rA'
  set Φ := spliceEquiv B A
  set Φ' := spliceEquiv B' A'
  have hspl := isSplicedEquiv_splice B rB A rA
  have hspl' := isSplicedEquiv_splice B' rB' A' rA'
  obtain ⟨hiso, hroot⟩ := isRootedDiagramIso_iff.mp hψ
  obtain ⟨hrot, hedge, hover, _⟩ := isDiagramIso_iff.mp hiso
  have hturn (z : Fin (4 * (b + a))) : ψ (D.crossingTurn z) = D'.crossingTurn (ψ z) := by
    rw [← D.crossingRotation_sq, ← D'.crossingRotation_sq, sq, sq, Perm.mul_apply, hrot, hrot,
      Perm.mul_apply]
  have hcomp (z : Fin (4 * (b + a))) : ψ (D.componentPerm z) = D'.componentPerm (ψ z) := by
    rw [D.componentPerm_def, D'.componentPerm_def, Perm.mul_apply, hturn, hedge, Perm.mul_apply]
  have hcomp_pow (j : ℕ) (z : Fin (4 * (b + a))) :
      ψ ((D.componentPerm ^ j) z) = (D'.componentPerm ^ j) (ψ z) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Perm.mul_apply, hcomp, ih, pow_succ', Perm.mul_apply]
  have hψ_rB : ψ (Φ (.inl rB)) = Φ' (.inl rB') := by
    calc ψ (Φ (.inl rB))
        = ψ (D.edgePair.val (Φ (.inr rA))) := by rw [splice_edgePair_inr_root]
      _ = D'.edgePair.val (ψ (Φ (.inr rA))) := hedge _
      _ = D'.edgePair.val (Φ' (.inr rA')) := by rw [hroot]
      _ = Φ' (.inl rB') := splice_edgePair_inr_root B' rB' A' rA'
  have hψ_erB : ψ (Φ (.inl (B.edgePair.val rB))) = Φ' (.inl (B'.edgePair.val rB')) := by
    calc ψ (Φ (.inl (B.edgePair.val rB)))
        = ψ ((D.componentPerm ^ (2 * b)) (Φ (.inr rA))) := by
            rw [splice_componentPerm_two_mul_root hb B rB hB_cc A rA]
      _ = (D'.componentPerm ^ (2 * b)) (ψ (Φ (.inr rA))) := hcomp_pow (2 * b) _
      _ = (D'.componentPerm ^ (2 * b)) (Φ' (.inr rA')) := by rw [hroot]
      _ = Φ' (.inl (B'.edgePair.val rB')) :=
            splice_componentPerm_two_mul_root hb B' rB' hB'_cc A' rA'
  have hψ_erA : ψ (Φ (.inr (A.edgePair.val rA))) = Φ' (.inr (A'.edgePair.val rA')) := by
    calc ψ (Φ (.inr (A.edgePair.val rA)))
        = ψ (D.edgePair.val (Φ (.inl (B.edgePair.val rB)))) := by
            rw [splice_edgePair_inl_edgePair_root]
      _ = D'.edgePair.val (ψ (Φ (.inl (B.edgePair.val rB)))) := hedge _
      _ = D'.edgePair.val (Φ' (.inl (B'.edgePair.val rB'))) := by rw [hψ_erB]
      _ = Φ' (.inr (A'.edgePair.val rA')) := splice_edgePair_inl_edgePair_root B' rB' A' rA'
  have hB_conn : B.toPermutationTriple.IsConnected :=
    isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hB_cc
  have hinl_maps : ∀ x : Fin (4 * b), ∃ x' : Fin (4 * b), ψ (Φ (.inl x)) = Φ' (.inl x') := by
    let P : Fin (4 * b) → Prop := fun u ↦ ∃ u' : Fin (4 * b), ψ (Φ (.inl u)) = Φ' (.inl u')
    have hrot_step : ∀ u : Fin (4 * b), P u ↔ P (B.crossingRotation u) := by
      intro u
      have hrB (z : Fin (4 * b)) : D.crossingRotation (Φ (.inl z)) =
          Φ (.inl (B.crossingRotation z)) := by
        rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl]
      have hrB' (z : Fin (4 * b)) : D'.crossingRotation (Φ' (.inl z)) =
          Φ' (.inl (B'.crossingRotation z)) := by
        rw [← hspl'.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl]
      constructor
      · rintro ⟨u', hu'⟩
        exact ⟨B'.crossingRotation u', by rw [← hrB, hrot, hu', hrB']⟩
      · rintro ⟨v', hv'⟩
        refine ⟨B'.crossingRotation⁻¹ v', ?_⟩
        apply D'.crossingRotation.injective
        rw [← hrot, hrB, hrB', perm_apply_inv_self, hv']
    let τ_del : Perm (Fin (4 * b)) := B.edgePair.val * Equiv.swap rB (B.edgePair.val rB)
    have hdel_fwd : ∀ u : Fin (4 * b), P u → P (τ_del u) := by
      intro u ⟨u', hu'⟩
      by_cases h1 : u = rB
      · have hfix : τ_del rB = rB := by simp [τ_del, Perm.mul_apply]
        rw [h1, hfix]; exact ⟨u', h1 ▸ hu'⟩
      by_cases h2 : u = B.edgePair.val rB
      · have hfix : τ_del (B.edgePair.val rB) = B.edgePair.val rB := by
          simp [τ_del, Perm.mul_apply]
        rw [h2, hfix]; exact ⟨u', h2 ▸ hu'⟩
      have hmove : τ_del u = B.edgePair.val u := by
        simp [τ_del, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hu'1 : u' ≠ rB' := fun heq ↦ h1 <| Sum.inl.inj <| Φ.injective <| ψ.injective <| by
        rw [hu', heq, hψ_rB]
      have hu'2 : u' ≠ B'.edgePair.val rB' := fun heq ↦
        h2 <| Sum.inl.inj <| Φ.injective <| ψ.injective <| by rw [hu', heq, hψ_erB]
      rw [hmove]
      refine ⟨B'.edgePair.val u', ?_⟩
      rw [← splice_edgePair_inl_internal B rB A rA h1 h2, hedge, hu',
        splice_edgePair_inl_internal B' rB' A' rA' hu'1 hu'2]
    have hdel_inv : Function.Involutive τ_del := fun u ↦ by
      by_cases h1 : u = rB
      · rw [h1]; simp [τ_del, Perm.mul_apply]
      by_cases h2 : u = B.edgePair.val rB
      · rw [h2]; simp [τ_del, Perm.mul_apply]
      have hm : τ_del u = B.edgePair.val u := by
        simp [τ_del, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hm1 : B.edgePair.val u ≠ rB := fun h ↦ h2 (by rw [← h, B.edgePair.apply_apply])
      have hm2 : B.edgePair.val u ≠ B.edgePair.val rB := fun h ↦ h1 (B.edgePair.val.injective h)
      rw [hm]
      simp [τ_del, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm1 hm2, B.edgePair.apply_apply]
    have hdel_step : ∀ u : Fin (4 * b), P u ↔ P (τ_del u) := fun u ↦
      ⟨hdel_fwd u, fun h ↦ by simpa [hdel_inv u] using hdel_fwd (τ_del u) h⟩
    have hpre := B.isPretransitive_deleteEdge hB_conn rB
    intro x
    obtain ⟨⟨g, hg⟩, hgx⟩ := hpre.exists_smul_eq rB x
    have hg_iff : ∀ u : Fin (4 * b), P u ↔ P (g u) := by
      refine Subgroup.closure_induction (p := fun g _ ↦ ∀ u, P u ↔ P (g u)) ?_ ?_ ?_ ?_ hg
      · intro σ hσ u
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
        rcases hσ with rfl | rfl
        · exact hrot_step u
        · exact hdel_step u
      · intro u; simp
      · intro σ₁ σ₂ _ _ ih₁ ih₂ u
        exact (ih₂ u).trans (ih₁ (σ₂ u))
      · intro σ _ ih u
        simpa using (ih (σ⁻¹ u)).symm
    have hrB_P : P rB := ⟨rB', hψ_rB⟩
    have hx_P : P (g rB) := (hg_iff rB).mp hrB_P
    rwa [show g rB = x from hgx] at hx_P
  let fB : Fin (4 * b) → Fin (4 * b) := fun x ↦ (hinl_maps x).choose
  have hfB_spec (x : Fin (4 * b)) : ψ (Φ (.inl x)) = Φ' (.inl (fB x)) :=
    (hinl_maps x).choose_spec
  have hfB_inj : Function.Injective fB := fun x₁ x₂ h ↦ by
    have := (hfB_spec x₁).trans ((congrArg (fun z ↦ Φ' (.inl z)) h).trans (hfB_spec x₂).symm)
    exact Sum.inl.inj (Φ.injective (ψ.injective this))
  let ψB : Perm (Fin (4 * b)) :=
    Equiv.ofBijective fB ⟨hfB_inj, Finite.surjective_of_injective hfB_inj⟩
  have hψB_apply (x : Fin (4 * b)) : ψ (Φ (.inl x)) = Φ' (.inl (ψB x)) := hfB_spec x
  have hinr_maps : ∀ y : Fin (4 * a), ∃ y' : Fin (4 * a), ψ (Φ (.inr y)) = Φ' (.inr y') := by
    intro y
    rcases hsum : Φ'.symm (ψ (Φ (.inr y))) with x' | y'
    · exfalso
      have hx' : ψ (Φ (.inr y)) = Φ' (.inl x') := by rw [← hsum, Φ'.apply_symm_apply]
      have hpre := hψB_apply (ψB.symm x')
      rw [ψB.apply_symm_apply, ← hx'] at hpre
      exact Sum.inl_ne_inr (Φ.injective (ψ.injective hpre))
    · exact ⟨y', by rw [← hsum, Φ'.apply_symm_apply]⟩
  let fA : Fin (4 * a) → Fin (4 * a) := fun y ↦ (hinr_maps y).choose
  have hfA_spec (y : Fin (4 * a)) : ψ (Φ (.inr y)) = Φ' (.inr (fA y)) :=
    (hinr_maps y).choose_spec
  have hfA_inj : Function.Injective fA := fun y₁ y₂ h ↦ by
    have := (hfA_spec y₁).trans ((congrArg (fun z ↦ Φ' (.inr z)) h).trans (hfA_spec y₂).symm)
    exact Sum.inr.inj (Φ.injective (ψ.injective this))
  let ψA : Perm (Fin (4 * a)) :=
    Equiv.ofBijective fA ⟨hfA_inj, Finite.surjective_of_injective hfA_inj⟩
  have hψA_apply (y : Fin (4 * a)) : ψ (Φ (.inr y)) = Φ' (.inr (ψA y)) := hfA_spec y
  have hψB_rB : ψB rB = rB' :=
    Sum.inl.inj (Φ'.injective ((hψB_apply rB).symm.trans hψ_rB))
  have hψB_erB : ψB (B.edgePair.val rB) = B'.edgePair.val rB' :=
    Sum.inl.inj (Φ'.injective ((hψB_apply _).symm.trans hψ_erB))
  have hψA_rA : ψA rA = rA' :=
    Sum.inr.inj (Φ'.injective ((hψA_apply rA).symm.trans hroot))
  have hψA_erA : ψA (A.edgePair.val rA) = A'.edgePair.val rA' :=
    Sum.inr.inj (Φ'.injective ((hψA_apply _).symm.trans hψ_erA))
  refine ⟨rootedIso_iff.mpr ⟨ψB, isRootedDiagramIso_iff.mpr
      ⟨isDiagramIso_iff.mpr ⟨?_, ?_, ?_, hB_cl⟩, hψB_rB⟩⟩,
    rootedIso_iff.mpr ⟨ψA, isRootedDiagramIso_iff.mpr
      ⟨isDiagramIso_iff.mpr ⟨?_, ?_, ?_, hA_cl⟩, hψA_rA⟩⟩⟩
  · intro x
    apply Sum.inl.inj; apply Φ'.injective
    have hr1 : D.crossingRotation (Φ (.inl x)) = Φ (.inl (B.crossingRotation x)) := by
      rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl]
    have hr2 : D'.crossingRotation (Φ' (.inl (ψB x))) =
        Φ' (.inl (B'.crossingRotation (ψB x))) := by
      rw [← hspl'.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl]
    rw [← hψB_apply, ← hr1, hrot, hψB_apply, hr2]
  · intro x
    by_cases h1 : x = rB
    · rw [h1, hψB_erB, hψB_rB]
    by_cases h2 : x = B.edgePair.val rB
    · rw [h2, B.edgePair.apply_apply, hψB_rB, hψB_erB, B'.edgePair.apply_apply]
    have hx'1 : ψB x ≠ rB' := fun heq ↦ h1 (ψB.injective (heq.trans hψB_rB.symm))
    have hx'2 : ψB x ≠ B'.edgePair.val rB' := fun heq ↦ h2 (ψB.injective (heq.trans hψB_erB.symm))
    apply Sum.inl.inj; apply Φ'.injective
    rw [← hψB_apply, ← splice_edgePair_inl_internal B rB A rA h1 h2, hedge, hψB_apply,
      splice_edgePair_inl_internal B' rB' A' rA' hx'1 hx'2]
  · intro x
    rw [← splice_halfEdgeIsOver_inl B' rB' A' rA', ← hψB_apply, hover,
      splice_halfEdgeIsOver_inl B rB A rA]
  · intro y
    apply Sum.inr.inj; apply Φ'.injective
    have hr1 : D.crossingRotation (Φ (.inr y)) = Φ (.inr (A.crossingRotation y)) := by
      rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr]
    have hr2 : D'.crossingRotation (Φ' (.inr (ψA y))) =
        Φ' (.inr (A'.crossingRotation (ψA y))) := by
      rw [← hspl'.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr]
    rw [← hψA_apply, ← hr1, hrot, hψA_apply, hr2]
  · intro y
    by_cases h1 : y = rA
    · rw [h1, hψA_erA, hψA_rA]
    by_cases h2 : y = A.edgePair.val rA
    · rw [h2, A.edgePair.apply_apply, hψA_rA, hψA_erA, A'.edgePair.apply_apply]
    have hy'1 : ψA y ≠ rA' := fun heq ↦ h1 (ψA.injective (heq.trans hψA_rA.symm))
    have hy'2 : ψA y ≠ A'.edgePair.val rA' := fun heq ↦ h2 (ψA.injective (heq.trans hψA_erA.symm))
    apply Sum.inr.inj; apply Φ'.injective
    rw [← hψA_apply, ← splice_edgePair_inr_internal B rB A rA h1 h2, hedge, hψA_apply,
      splice_edgePair_inr_internal B' rB' A' rA' hy'1 hy'2]
  · intro y
    rw [← splice_halfEdgeIsOver_inr B' rB' A' rA', ← hψA_apply, hover,
      splice_halfEdgeIsOver_inr B rB A rA]

/-- **Supermultiplicativity of `ChapmanDiagram mode` cardinalities**: for every
`mode ∈ {.gen, .red}` and all `a b : ℕ`,
`Nat.card (ChapmanDiagram mode a) * Nat.card (ChapmanDiagram mode b) ≤
  Nat.card (ChapmanDiagram mode (a + b))`. -/
theorem card_chapmanDiagram_mul_le (mode : DiagramMode) (a b : ℕ) :
    Nat.card (ChapmanDiagram mode a) * Nat.card (ChapmanDiagram mode b) ≤
      Nat.card (ChapmanDiagram mode (a + b)) := by
  classical
  by_cases ha : mode.threshold ≤ a
  swap
  · have hemp : ¬ Nonempty (ChapmanDiagram mode a) :=
      mt (nonempty_chapmanDiagram_iff mode a).mp ha
    have : IsEmpty (ChapmanDiagram mode a) := not_nonempty_iff.mp hemp
    simp
  by_cases hb : mode.threshold ≤ b
  swap
  · have hemp : ¬ Nonempty (ChapmanDiagram mode b) :=
      mt (nonempty_chapmanDiagram_iff mode b).mp hb
    have : IsEmpty (ChapmanDiagram mode b) := not_nonempty_iff.mp hemp
    simp
  have hth_pos : 1 ≤ mode.threshold := by
    cases mode <;> simp
  have ha1 : 1 ≤ a := le_trans hth_pos ha
  have hb1 : 1 ≤ b := le_trans hth_pos hb
  let f : ChapmanDiagram mode a × ChapmanDiagram mode b → ChapmanDiagram mode (b + a) :=
    fun ⟨Ca, Cb⟩ ↦
      let xa := Quotient.out Ca
      let xb := Quotient.out Cb
      have ha_cc : xa.1.1.crossingComponentCount = 1 :=
        ((xa.1.1.componentCount_eq_one_iff_of_pos ha1).mp xa.2.2.2.1).1
      have hb_cc : xb.1.1.crossingComponentCount = 1 :=
        ((xb.1.1.componentCount_eq_one_iff_of_pos hb1).mp xb.2.2.2.1).1
      have ha_conn := isConnected_toPermutationTriple_of_crossingComponentCount_eq_one ha_cc
      have hb_conn := isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hb_cc
      let D := xb.1.1.splice xb.1.2 xa.1.1 xa.1.2
      let rD := spliceEquiv xb.1.1 xa.1.1 (.inr xa.1.2)
      have hspl := isSplicedEquiv_splice xb.1.1 xb.1.2 xa.1.1 xa.1.2
      have hD_conn := splice_isConnected hb_conn ha_conn
      have hD_plan := (hspl.isPlanar_iff hb_conn ha_conn hD_conn).mpr ⟨xb.2.2.1, xa.2.2.1⟩
      have hD_cc : D.crossingComponentCount = 1 := by
        rw [hspl.crossingComponentCount_eq, hb_cc, ha_cc]
      have hD_comp : D.componentCount = 1 := by
        rw [D.componentCount_eq, hD_cc, splice_crossinglessComponentCount]
      have hD_red : mode = .red → D.IsReduced := fun hm ↦
        (hspl.isReduced_iff hb_conn ha_conn xb.2.2.1 xa.2.2.1).mpr ⟨xb.2.2.2.2 hm, xa.2.2.2.2 hm⟩
      toChapmanDiagram mode (b + a)
        ⟨(D, rD), splice_halfEdge _ _ _ _, hD_plan, hD_comp, hD_red⟩
  have hinj : Function.Injective f := by
    rintro ⟨Ca, Cb⟩ ⟨Ca', Cb'⟩ heq
    obtain ⟨ψ, hψ⟩ := rootedIso_iff.mp (toChapmanDiagram_eq_iff.mp heq)
    have hb_pair := ((Quotient.out Cb).1.1.componentCount_eq_one_iff_of_pos hb1).mp
      (Quotient.out Cb).2.2.2.1
    have hb'_pair := ((Quotient.out Cb').1.1.componentCount_eq_one_iff_of_pos hb1).mp
      (Quotient.out Cb').2.2.2.1
    have ha_pair := ((Quotient.out Ca).1.1.componentCount_eq_one_iff_of_pos ha1).mp
      (Quotient.out Ca).2.2.2.1
    have ha'_pair := ((Quotient.out Ca').1.1.componentCount_eq_one_iff_of_pos ha1).mp
      (Quotient.out Ca').2.2.2.1
    obtain ⟨hisoB, hisoA⟩ := rootedIso_of_splice_iso hb1 hb_pair.1 hb'_pair.1
      (hb_pair.2.trans hb'_pair.2.symm) (ha_pair.2.trans ha'_pair.2.symm) hψ
    have hCa : Ca = Ca' := by
      have ho1 : toChapmanDiagram mode a (Quotient.out Ca) = Ca := by
        rw [toChapmanDiagram_def]; exact Quotient.out_eq Ca
      have ho2 : toChapmanDiagram mode a (Quotient.out Ca') = Ca' := by
        rw [toChapmanDiagram_def]; exact Quotient.out_eq Ca'
      rw [← ho1, ← ho2]
      exact toChapmanDiagram_eq_iff.mpr hisoA
    have hCb : Cb = Cb' := by
      have ho1 : toChapmanDiagram mode b (Quotient.out Cb) = Cb := by
        rw [toChapmanDiagram_def]; exact Quotient.out_eq Cb
      have ho2 : toChapmanDiagram mode b (Quotient.out Cb') = Cb' := by
        rw [toChapmanDiagram_def]; exact Quotient.out_eq Cb'
      rw [← ho1, ← ho2]
      exact toChapmanDiagram_eq_iff.mpr hisoB
    exact Prod.ext hCa hCb
  rw [Nat.add_comm a b, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective f hinj

end Supermultiplicativity

section FeketeGrowthConstant

/-- **Exponential growth constant of `ChapmanDiagram mode`**:
`μ(mode) = sup_{n ≥ mode.threshold} |ChapmanDiagram mode n|^{1 / n}`. -/
noncomputable def chapmanGrowthConstant (mode : DiagramMode) : ℝ :=
  sSup ((fun n : ℕ ↦ (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))) ''
    Set.Ici mode.threshold)

/-- Definitional unfolding of `TauCeti.PDCode.chapmanGrowthConstant`. -/
theorem chapmanGrowthConstant_def (mode : DiagramMode) :
    chapmanGrowthConstant mode =
      sSup ((fun n : ℕ ↦ (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))) ''
        Set.Ici mode.threshold) := (rfl)

private theorem bddAbove_chapmanGrowthSet (mode : DiagramMode) :
    BddAbove ((fun n : ℕ ↦ (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))) ''
      Set.Ici mode.threshold) := by
  refine ⟨(2 ^ 20 : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hth_pos : 1 ≤ mode.threshold := by cases mode <;> simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hth_pos hn)
  have hcard : (Nat.card (ChapmanDiagram mode n) : ℝ) ≤ ((2 ^ 20 : ℝ)) ^ n := by
    exact_mod_cast card_chapmanDiagram_le_pow mode n
  calc (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))
      ≤ (((2 ^ 20 : ℝ)) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    _ = (2 ^ 20 : ℝ) ^ ((n : ℝ) * (1 / (n : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ = 2 ^ 20 := by
        rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- `1 ≤ chapmanGrowthConstant mode` for every `mode ∈ {.gen, .red}`. -/
theorem one_le_chapmanGrowthConstant (mode : DiagramMode) :
    1 ≤ chapmanGrowthConstant mode := by
  let n₀ := mode.threshold
  have hnonempty : Nonempty (ChapmanDiagram mode n₀) :=
    (nonempty_chapmanDiagram_iff mode n₀).mpr le_rfl
  have hcard_ge : (1 : ℝ) ≤ (Nat.card (ChapmanDiagram mode n₀) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) ≤ (Nat.card (ChapmanDiagram mode n₀) : ℝ) ^ (1 / (n₀ : ℝ)) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / (n₀ : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (Nat.card (ChapmanDiagram mode n₀) : ℝ) ^ (1 / (n₀ : ℝ)) :=
          Real.rpow_le_rpow zero_le_one hcard_ge (by positivity)
  exact le_trans h1 (le_csSup (bddAbove_chapmanGrowthSet mode) ⟨n₀, Set.mem_Ici.mpr le_rfl, rfl⟩)

/-- `chapmanGrowthConstant mode ≤ 2 ^ 20` for every `mode ∈ {.gen, .red}`. -/
theorem chapmanGrowthConstant_le (mode : DiagramMode) :
    chapmanGrowthConstant mode ≤ 2 ^ 20 := by
  refine csSup_le ⟨_, ⟨mode.threshold, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hth_pos : 1 ≤ mode.threshold := by cases mode <;> simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hth_pos hn)
  have hcard : (Nat.card (ChapmanDiagram mode n) : ℝ) ≤ ((2 ^ 20 : ℝ)) ^ n := by
    exact_mod_cast card_chapmanDiagram_le_pow mode n
  calc (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))
      ≤ (((2 ^ 20 : ℝ)) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    _ = (2 ^ 20 : ℝ) ^ ((n : ℝ) * (1 / (n : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ = 2 ^ 20 := by
        rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- **Universal Fekete upper bound**: `(Nat.card (ChapmanDiagram mode n) : ℝ) ≤
chapmanGrowthConstant mode ^ n` for every `n : ℕ`. -/
theorem card_chapmanDiagram_le_chapmanGrowthConstant_pow (mode : DiagramMode) (n : ℕ) :
    (Nat.card (ChapmanDiagram mode n) : ℝ) ≤ chapmanGrowthConstant mode ^ n := by
  have hμ_nn : 0 ≤ chapmanGrowthConstant mode :=
    le_trans zero_le_one (one_le_chapmanGrowthConstant mode)
  by_cases hn : mode.threshold ≤ n
  · have hth_pos : 1 ≤ mode.threshold := by cases mode <;> simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hth_pos hn)
    have hle : (Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ)) ≤
        chapmanGrowthConstant mode :=
      le_csSup (bddAbove_chapmanGrowthSet mode) ⟨n, Set.mem_Ici.mpr hn, rfl⟩
    calc (Nat.card (ChapmanDiagram mode n) : ℝ)
        = ((Nat.card (ChapmanDiagram mode n) : ℝ) ^ (1 / (n : ℝ))) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ chapmanGrowthConstant mode ^ n :=
            pow_le_pow_left₀ (by positivity) hle n
  · have hemp : ¬ Nonempty (ChapmanDiagram mode n) :=
      mt (nonempty_chapmanDiagram_iff mode n).mp hn
    have : IsEmpty (ChapmanDiagram mode n) := not_nonempty_iff.mp hemp
    simp [pow_nonneg hμ_nn]

private theorem card_chapmanDiagram_pow_mul_le (mode : DiagramMode) (p r : ℕ) :
    ∀ q : ℕ, Nat.card (ChapmanDiagram mode p) ^ q * Nat.card (ChapmanDiagram mode r) ≤
      Nat.card (ChapmanDiagram mode (q * p + r)) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    calc Nat.card (ChapmanDiagram mode p) ^ (q + 1) * Nat.card (ChapmanDiagram mode r)
        = Nat.card (ChapmanDiagram mode p) *
            (Nat.card (ChapmanDiagram mode p) ^ q * Nat.card (ChapmanDiagram mode r)) := by ring
      _ ≤ Nat.card (ChapmanDiagram mode p) * Nat.card (ChapmanDiagram mode (q * p + r)) :=
            Nat.mul_le_mul_left _ ih
      _ ≤ Nat.card (ChapmanDiagram mode (p + (q * p + r))) :=
            card_chapmanDiagram_mul_le mode p (q * p + r)
      _ = Nat.card (ChapmanDiagram mode ((q + 1) * p + r)) := by
            congr 2; ring

/-- **Fekete supermultiplicative lower bound**: for every `0 < μ₀ < chapmanGrowthConstant mode`,
there exists a positive constant `K > 0` such that `μ₀ ^ n ≤ K * |ChapmanDiagram mode n|` for all
`n ≥ mode.threshold`. -/
theorem exists_pow_le_mul_card_chapmanDiagram (mode : DiagramMode) {μ₀ : ℝ}
    (hpos : 0 < μ₀) (hlt : μ₀ < chapmanGrowthConstant mode) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, mode.threshold ≤ n →
      μ₀ ^ n ≤ K * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
  let n₀ := mode.threshold
  have hth_pos : 1 ≤ n₀ := by cases mode <;> simp [n₀]
  rw [chapmanGrowthConstant_def] at hlt
  obtain ⟨y, hy, hμy⟩ := exists_lt_of_lt_csSup (Set.nonempty_Ici.image _) hlt
  rcases hy with ⟨p, hp, rfl⟩
  dsimp only at hμy
  have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_trans hth_pos hp)
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hpow_p : μ₀ ^ p ≤ (Nat.card (ChapmanDiagram mode p) : ℝ) := by
    calc μ₀ ^ p ≤ ((Nat.card (ChapmanDiagram mode p) : ℝ) ^ (1 / (p : ℝ))) ^ p :=
          pow_le_pow_left₀ hpos.le hμy.le p
      _ = (Nat.card (ChapmanDiagram mode p) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            one_div_mul_cancel hpR_pos.ne', Real.rpow_one]
  let K : ℝ := max 1 (μ₀ ^ (n₀ + p))
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  let q := (n - n₀) / p
  let s := (n - n₀) % p
  let r := n₀ + s
  have hdecomp : n = q * p + r := by
    have hdiv := Nat.div_add_mod (n - n₀) p
    rw [Nat.mul_comm] at hdiv
    dsimp only [q, s, r]
    omega
  have hr_ge : n₀ ≤ r := Nat.le_add_right _ _
  have hr_le : r ≤ n₀ + p := by
    have hs_lt : s < p := Nat.mod_lt _ hp_pos
    omega
  have hdr_pos : 1 ≤ Nat.card (ChapmanDiagram mode r) := by
    have : Nonempty (ChapmanDiagram mode r) := (nonempty_chapmanDiagram_iff mode r).mpr hr_ge
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hdn_ge : (Nat.card (ChapmanDiagram mode p) : ℝ) ^ q ≤
      (Nat.card (ChapmanDiagram mode n) : ℝ) := by
    have hnat : Nat.card (ChapmanDiagram mode p) ^ q ≤ Nat.card (ChapmanDiagram mode n) := by
      calc Nat.card (ChapmanDiagram mode p) ^ q
          = Nat.card (ChapmanDiagram mode p) ^ q * 1 := (Nat.mul_one _).symm
        _ ≤ Nat.card (ChapmanDiagram mode p) ^ q * Nat.card (ChapmanDiagram mode r) :=
              Nat.mul_le_mul_left _ hdr_pos
        _ ≤ Nat.card (ChapmanDiagram mode (q * p + r)) :=
              card_chapmanDiagram_pow_mul_le mode p r q
        _ = Nat.card (ChapmanDiagram mode n) := by rw [← hdecomp]
    exact_mod_cast hnat
  have hqp : μ₀ ^ (q * p) ≤ (Nat.card (ChapmanDiagram mode n) : ℝ) := by
    calc μ₀ ^ (q * p) = (μ₀ ^ p) ^ q := by rw [Nat.mul_comm q p, pow_mul]
      _ ≤ (Nat.card (ChapmanDiagram mode p) : ℝ) ^ q :=
            pow_le_pow_left₀ (pow_nonneg hpos.le p) hpow_p q
      _ ≤ (Nat.card (ChapmanDiagram mode n) : ℝ) := hdn_ge
  have hr_bound : μ₀ ^ r ≤ K := by
    by_cases h1 : 1 ≤ μ₀
    · exact le_trans (pow_le_pow_right₀ h1 hr_le) (le_max_right _ _)
    · push Not at h1
      exact le_trans (pow_le_one₀ hpos.le h1.le) (le_max_left _ _)
  calc μ₀ ^ n = μ₀ ^ (q * p) * μ₀ ^ r := by rw [hdecomp, pow_add]
    _ ≤ (Nat.card (ChapmanDiagram mode n) : ℝ) * K :=
          mul_le_mul hqp hr_bound (pow_nonneg hpos.le r) (Nat.cast_nonneg _)
    _ = K * (Nat.card (ChapmanDiagram mode n) : ℝ) := mul_comm _ _

end FeketeGrowthConstant

end TauCeti.PDCode
