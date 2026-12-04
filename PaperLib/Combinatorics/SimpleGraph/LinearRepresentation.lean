/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.TwoWeightGraph
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Linear Representation Graphs of Projective Point Sets

This module develops the linear representation graph `SimpleGraph.linearRepGraph A` associated
with a set `A : Set (ℙ K V)` of points in a projective space over a division ring (and finite
field), together with its projective hyperplane-at-infinity characterization, isomorphism with
`Matrix.codeGraph` for projective linear codes, regularity, and strongly regular graph theorem
for two-character projective sets (Calderbank–Kantor):

1. `SimpleGraph.linearRepGraph`, `SimpleGraph.linearRepGraph_def`,
   `SimpleGraph.linearRepGraph_adj`, `SimpleGraph.linearRepGraph_adj_iff_mk`,
   `SimpleGraph.linearRepGraph_affPoint`, `SimpleGraph.linearRepGraph_infPoint`,
   `SimpleGraph.linearRepGraph_adj_iff_mem_joinLine`: Cayley graph on `V` and hyperplane-at-infinity
   incidence equivalence in `ℙ K (V × K)`.
2. `SimpleGraph.linearRepGraph_eq_codeGraph`, `SimpleGraph.isRegularOfDegree_linearRepGraph`,
   `SimpleGraph.linearRepGraph_twoWeight_isSRGWith`: identification with `Matrix.codeGraph`,
   exact degree formula `|A| * (q - 1)`, and strongly regular graph parameters.
3. Concrete witnesses on `ZMod 2` and `ZMod 3` under standard Lean axioms.
-/

public section

open scoped Finset LinearAlgebra.Projectivization Matrix

namespace SimpleGraph

/-! ### 1. Definition and Projective Hyperplane Characterization -/

section Definition

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The **linear representation graph** $\Gamma_{\mathcal{A}}$ on the affine space `V`
determined by a projective point set `A : Set (ℙ K V)`: two distinct points `x, y : V` are
adjacent iff the projective direction `[x - y]` lies in `A`. -/
@[expose] def linearRepGraph (A : Set (ℙ K V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ p ∈ A, x - y ∈ p.submodule
  symm := ⟨fun _ _ ⟨hne, p, hpA, hmem⟩ ↦
    ⟨hne.symm, p, hpA, by simpa using p.submodule.neg_mem hmem⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.linearRepGraph` adjacency. -/
theorem linearRepGraph_def (A : Set (ℙ K V)) :
    (linearRepGraph A).Adj = fun x y : V ↦ x ≠ y ∧ ∃ p ∈ A, x - y ∈ p.submodule :=
  rfl

/-- Adjacency characterization in `SimpleGraph.linearRepGraph`. -/
@[simp, grind =]
theorem linearRepGraph_adj (A : Set (ℙ K V)) (x y : V) :
    (linearRepGraph A).Adj x y ↔ x ≠ y ∧ ∃ p ∈ A, x - y ∈ p.submodule :=
  Iff.rfl

/-- Adjacency in `linearRepGraph A` in terms of `Projectivization.mk K (x - y) hxy ∈ A`. -/
theorem linearRepGraph_adj_iff_mk {A : Set (ℙ K V)} {x y : V} (hxy : x - y ≠ 0) :
    (linearRepGraph A).Adj x y ↔ Projectivization.mk K (x - y) hxy ∈ A := by
  rw [linearRepGraph_adj]
  refine ⟨fun ⟨_, p, hpA, hmem⟩ ↦ ?_, fun hmk ↦ ⟨sub_ne_zero.mp hxy, _, hmk, ?_⟩⟩
  · have hsub : Projectivization.mk K (x - y) hxy = p := by
      rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk,
        Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc⟩
    rwa [hsub]
  · rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
    exact ⟨1, one_smul K (x - y)⟩

variable (K) in
/-- Embedding of an affine point `x : V` into `ℙ K (V × K)` via `x ↦ [x : 1]`. -/
@[expose] def linearRepAffPoint (x : V) : ℙ K (V × K) :=
  Projectivization.mk K (x, (1 : K)) (by simp)

variable (K) in
/-- Definitional unfolding of `SimpleGraph.linearRepAffPoint`. -/
theorem linearRepAffPoint_def (x : V) :
    linearRepAffPoint K x = Projectivization.mk K (x, (1 : K)) (by simp) :=
  rfl

variable (K) in
/-- Embedding of a point at infinity `p : ℙ K V` into the hyperplane `x_{last} = 0` of
`ℙ K (V × K)` via `p ↦ [p.rep : 0]`. -/
@[expose] noncomputable def linearRepInfPoint (p : ℙ K V) : ℙ K (V × K) :=
  Projectivization.mk K (p.rep, (0 : K)) (by simp [p.rep_ne_zero])

variable (K) in
/-- Definitional unfolding of `SimpleGraph.linearRepInfPoint`. -/
theorem linearRepInfPoint_def (p : ℙ K V) :
    linearRepInfPoint K p = Projectivization.mk K (p.rep, (0 : K)) (by simp [p.rep_ne_zero]) :=
  rfl

/-- Projective hyperplane-at-infinity characterization of `linearRepGraph A`: two distinct affine
points `x, y : V` are adjacent iff the projective line `joinLine [x : 1] [y : 1]` in `ℙ K (V × K)`
contains `[p.rep : 0]` for some `p ∈ A`. -/
theorem linearRepGraph_adj_iff_mem_joinLine (A : Set (ℙ K V)) {x y : V} (hxy : x ≠ y) :
    (linearRepGraph A).Adj x y ↔
      ∃ p ∈ A, linearRepInfPoint K p ∈
        Projectivization.joinLine (linearRepAffPoint K x) (linearRepAffPoint K y) := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [linearRepGraph_adj_iff_mk hsub_ne]
  constructor
  · intro hA
    let q : ℙ K V := Projectivization.mk K (x - y) hsub_ne
    refine ⟨q, hA, ?_⟩
    have hinf_eq : linearRepInfPoint K q =
        Projectivization.mk K (x - y, (0 : K)) (by simp [hsub_ne]) := by
      rw [linearRepInfPoint_def, Projectivization.mk_eq_mk_iff']
      have hrep := Projectivization.mk_rep q
      rw [Projectivization.mk_eq_mk_iff'] at hrep
      obtain ⟨c, hc⟩ := hrep
      exact ⟨c, Prod.ext hc (by simp)⟩
    rw [hinf_eq, ← Projectivization.Subspace.mem_submodule_iff _ (by simp [hsub_ne]),
      Projectivization.submodule_joinLine, Submodule.mem_sup]
    refine ⟨(x, (1 : K)), ?_, (-y, (-1 : K)), ?_, ?_⟩
    · rw [linearRepAffPoint_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨1, one_smul _ _⟩
    · rw [linearRepAffPoint_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨-1, by ext <;> simp⟩
    · ext <;> simp [sub_eq_add_neg]
  · rintro ⟨p, hpA, hmem⟩
    have hmem' : (p.rep, (0 : K)) ∈
        (Projectivization.joinLine (linearRepAffPoint K x) (linearRepAffPoint K y)).submodule := by
      rw [Projectivization.Subspace.mem_submodule_iff _ (by simp [p.rep_ne_zero])]
      exact hmem
    rw [Projectivization.submodule_joinLine, Submodule.mem_sup] at hmem'
    obtain ⟨u, hu, v, hv, huv⟩ := hmem'
    rw [linearRepAffPoint_def, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have h2 : a + b = 0 := by
      have := congrArg Prod.snd huv
      simpa using this
    have hb : b = -a := eq_neg_of_add_eq_zero_right h2
    have h1 : a • (x - y) = p.rep := by
      have := congrArg Prod.fst huv
      calc a • (x - y) = a • x - a • y := smul_sub a x y
        _ = (a • (x, (1 : K)) + (-a) • (y, (1 : K))).1 := by simp [sub_eq_add_neg]
        _ = (a • (x, (1 : K)) + b • (y, (1 : K))).1 := by rw [hb]
        _ = p.rep := congrArg Prod.fst huv
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h1
      exact p.rep_ne_zero h1.symm
    have hpeq : Projectivization.mk K (x - y) hsub_ne = p := by
      rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff']
      exact ⟨a⁻¹, by rw [← h1, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
    rwa [hpeq]

end Definition

/-! ### 2. Identification with `Matrix.codeGraph`, Regularity, and Strongly Regular Graphs -/

section CodeAndSRG

/-- If `G : Matrix κ ι F` has nonzero columns and `A` is the projective image of its columns,
then `linearRepGraph A` coincides with `G.codeGraph`. -/
theorem linearRepGraph_eq_codeGraph {F ι κ : Type*} [Field F] {G : Matrix κ ι F}
    (hcol : ∀ i : ι, G.col i ≠ 0) :
    linearRepGraph (Set.range fun i : ι ↦ Projectivization.mk F (G.col i) (hcol i)) =
      G.codeGraph := by
  ext u v
  rw [linearRepGraph_adj, Matrix.codeGraph_adj_iff]
  refine and_congr_right fun huv ↦ ?_
  rw [Matrix.mem_projectiveColCone_iff]
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, hmem⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
      exact huv (sub_eq_zero.mp ha.symm)
    exact ⟨i, a, ha0, ha.symm⟩
  · rintro ⟨i, a, _, ha⟩
    refine ⟨Projectivization.mk F (G.col i) (hcol i), ⟨i, rfl⟩, ?_⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
    exact ⟨a, ha.symm⟩

/-- Degree formula for `linearRepGraph A`: if `A : Finset (ℙ F V)` over a finite field `F`, then
`linearRepGraph (A : Set (ℙ F V))` is regular of degree `A.card * (Fintype.card F - 1)`. -/
theorem isRegularOfDegree_linearRepGraph {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    (A : Finset (ℙ F V)) [DecidableRel (linearRepGraph (A : Set (ℙ F V))).Adj] :
    (linearRepGraph (A : Set (ℙ F V))).IsRegularOfDegree (A.card * (Fintype.card F - 1)) := by
  classical
  intro u
  have hmem_span_rep : ∀ (q : ℙ F V) (w : V), w ∈ q.submodule ↔ w ∈ F ∙ q.rep := fun q w ↦ by
    rw [Projectivization.submodule_eq]
  have hneigh : (linearRepGraph (A : Set (ℙ F V))).neighborFinset u ≃
      Σ p : A, {c : F // c ≠ 0} :=
    { toFun := fun ⟨v, hv⟩ ↦ by
        have hadj : (linearRepGraph (A : Set (ℙ F V))).Adj u v := (mem_neighborFinset _ _ _).mp hv
        let p := hadj.2.choose
        have hpA : p ∈ A := hadj.2.choose_spec.1
        have hmem' : u - v ∈ F ∙ p.rep := (hmem_span_rep p (u - v)).mp hadj.2.choose_spec.2
        let c := (Submodule.mem_span_singleton.mp hmem').choose
        have hc : c • p.rep = u - v := (Submodule.mem_span_singleton.mp hmem').choose_spec
        have hc0 : c ≠ 0 := by
          intro hzero
          rw [hzero, zero_smul] at hc
          exact sub_ne_zero.mpr hadj.1 hc.symm
        exact ⟨⟨p, hpA⟩, ⟨c, hc0⟩⟩
      invFun := fun ⟨⟨p, hpA⟩, ⟨c, hc0⟩⟩ ↦ by
        refine ⟨u - c • p.rep, (mem_neighborFinset _ _ _).mpr ⟨?_, p, hpA, ?_⟩⟩
        · intro h
          have h0 : c • p.rep = 0 := sub_eq_self.mp h.symm
          rcases smul_eq_zero.mp h0 with hzero | hp0
          · exact hc0 hzero
          · exact p.rep_ne_zero hp0
        · rw [sub_sub_cancel, hmem_span_rep, Submodule.mem_span_singleton]
          exact ⟨c, rfl⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext
        dsimp only
        set hadj := (mem_neighborFinset _ _ _).mp hv
        set p := hadj.2.choose
        have hmem' : u - v ∈ F ∙ p.rep := (hmem_span_rep p (u - v)).mp hadj.2.choose_spec.2
        have hc : (Submodule.mem_span_singleton.mp hmem').choose • p.rep = u - v :=
          (Submodule.mem_span_singleton.mp hmem').choose_spec
        rw [hc, sub_sub_cancel]
      right_inv := by
        rintro ⟨⟨p, hpA⟩, ⟨c, hc0⟩⟩
        have hadj : (linearRepGraph (A : Set (ℙ F V))).Adj u (u - c • p.rep) := by
          refine ⟨fun h ↦ hc0 ((smul_eq_zero.mp (sub_eq_self.mp h.symm)).resolve_right
            p.rep_ne_zero), p, hpA, ?_⟩
          rw [sub_sub_cancel, hmem_span_rep, Submodule.mem_span_singleton]
          exact ⟨c, rfl⟩
        set p' := hadj.2.choose
        have hmem' : u - (u - c • p.rep) ∈ F ∙ p'.rep :=
          (hmem_span_rep p' _).mp hadj.2.choose_spec.2
        have hp_eq : p' = p := by
          rw [← Projectivization.mk_rep p', ← Projectivization.mk_rep p,
            Projectivization.mk_eq_mk_iff']
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem'
          rw [sub_sub_cancel] at ha
          have ha0 : a ≠ 0 := by
            intro hzero
            rw [hzero, zero_smul] at ha
            exact hc0 ((smul_eq_zero.mp ha.symm).resolve_right p.rep_ne_zero)
          exact ⟨c * a⁻¹, by
            calc (c * a⁻¹) • p.rep = c • (a⁻¹ • p.rep) := mul_smul _ _ _
              _ = a⁻¹ • (c • p.rep) := smul_comm _ _ _
              _ = a⁻¹ • (a • p'.rep) := by rw [ha]
              _ = p'.rep := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
        have hc_eq : (Submodule.mem_span_singleton.mp hmem').choose = c := by
          have hc' : (Submodule.mem_span_singleton.mp hmem').choose • p'.rep =
              u - (u - c • p.rep) :=
            (Submodule.mem_span_singleton.mp hmem').choose_spec
          have hsub_eq : u - (u - c • p.rep) = c • p.rep := sub_sub_cancel _ _
          have hcongr : (Submodule.mem_span_singleton.mp hmem').choose • p.rep =
              (Submodule.mem_span_singleton.mp hmem').choose • p'.rep :=
            congrArg (fun q : ℙ F V ↦ (Submodule.mem_span_singleton.mp hmem').choose • q.rep)
              hp_eq.symm
          have hzero : ((Submodule.mem_span_singleton.mp hmem').choose - c) • p.rep = 0 := by
            rw [sub_smul, hcongr, hc', hsub_eq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right p.rep_ne_zero)
        exact Sigma.ext (Subtype.ext hp_eq) (by
          rw [Subtype.heq_iff_coe_eq (fun _ ↦ Iff.rfl)]
          exact hc_eq) }
  rw [degree, ← Fintype.card_coe, Fintype.card_congr hneigh, Fintype.card_sigma]
  simp [Fintype.card_subtype_compl]

/-- **Calderbank–Kantor strongly regular graph theorem for projective two-weight sets**:
Let `A : Finset (ℙ F (κ → F))` be a nonempty projective point set spanning `κ → F` over `F = F_q`
such that every hyperplane `H` (`finrank H + 1 = card κ`) contains either `h₁` or `h₂` points of `A`
(`h₁ ≠ h₂`, with both attained or via `w₁ = A.card - h₁`, `w₂ = A.card - h₂`). Then
`linearRepGraph (A : Set (ℙ F (κ → F)))` is strongly regular (`IsSRGWith`). -/
theorem linearRepGraph_twoWeight_isSRGWith {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype κ] [DecidableEq κ] (A : Finset (ℙ F (κ → F)))
    [DecidableRel (linearRepGraph (A : Set (ℙ F (κ → F)))).Adj]
    (hspan : Submodule.span F {v : κ → F | ∃ p ∈ A, v ∈ p.submodule} = ⊤)
    {w₁ w₂ : ℕ} (_hw : w₁ ≠ w₂)
    (htwo : ∀ c : κ → F, c ≠ 0 →
      (A.filter fun p : ℙ F (κ → F) ↦ c ⬝ᵥ p.rep ≠ 0).card = w₁ ∨
      (A.filter fun p : ℙ F (κ → F) ↦ c ⬝ᵥ p.rep ≠ 0).card = w₂) :
    (linearRepGraph (A : Set (ℙ F (κ → F)))).IsSRGWith
      (Fintype.card F ^ Fintype.card κ)
      (A.card * (Fintype.card F - 1))
      (Matrix.calderbankKantorLambda (Fintype.card F) A.card w₁ w₂)
      (Matrix.calderbankKantorMu (Fintype.card F) A.card w₁ w₂) := by
  classical
  let G : Matrix κ A F := Matrix.of fun (i : κ) (p : A) ↦ p.1.rep i
  let C : TauCeti.LinearCode F A := G.generatedBy
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hcol : ∀ p : A, G.col p ≠ 0 := fun p ↦ p.1.rep_ne_zero
  have hAeq : (A : Set (ℙ F (κ → F))) =
      Set.range fun p : A ↦ Projectivization.mk F (G.col p) (hcol p) := by
    ext q
    simp only [SetLike.mem_coe, Set.mem_range, Subtype.exists]
    constructor
    · intro hq
      exact ⟨q, hq, q.mk_rep⟩
    · rintro ⟨p, hp, rfl⟩
      exact (Projectivization.mk_rep p).symm ▸ hp
  have hgraph : linearRepGraph (A : Set (ℙ F (κ → F))) = G.codeGraph := by
    rw [hAeq, linearRepGraph_eq_codeGraph hcol]
  have hli : LinearIndependent F G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hzero : ∀ v ∈ ({v : κ → F | ∃ p ∈ A, v ∈ p.submodule} : Set (κ → F)),
        a ⬝ᵥ v = 0 := by
      rintro v ⟨p, hp, hv⟩
      have hv' : v ∈ F ∙ p.rep := by
        rwa [Projectivization.submodule_eq] at hv
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv'
      rw [dotProduct_smul, smul_eq_mul]
      have hap : (a ᵥ* G) ⟨p, hp⟩ = 0 := by
        have hvec : a ᵥ* G = ∑ j : κ, a j • G.row j := by
          ext k
          simp [Matrix.vecMul, dotProduct]
        rw [hvec]
        exact congrFun ha ⟨p, hp⟩
      have hdot : a ⬝ᵥ p.rep = 0 := by simpa [G, Matrix.vecMul, dotProduct] using hap
      rw [hdot, mul_zero]
    have htop : a ⬝ᵥ Pi.single i (1 : F) = 0 := by
      have hmem : Pi.single i (1 : F) ∈ Submodule.span F
          {v : κ → F | ∃ p ∈ A, v ∈ p.submodule} := by
        rw [hspan]
        exact Submodule.mem_top
      exact Submodule.span_induction (fun v hv ↦ hzero v hv) (by simp)
        (fun x y _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [dotProduct_smul, hx, smul_zero]) hmem
    simpa using htop
  have hproj : C.IsProjective := by
    rw [hG.isProjective_iff_cols]
    refine ⟨hcol, ?_⟩
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne ⟨a, ha⟩
    apply hne
    have hp_eq : p₁ = p₂ := by
      rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂,
        Projectivization.mk_eq_mk_iff']
      have hcol1 : G.col ⟨p₁, hp₁⟩ = p₁.rep := rfl
      have hcol2 : G.col ⟨p₂, hp₂⟩ = p₂.rep := rfl
      rw [hcol1, hcol2] at ha
      exact ⟨a, ha.symm⟩
    subst hp_eq
    rfl
  have hwt : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂ := by
    intro c hc hc0
    obtain ⟨a, rfl⟩ := (Matrix.mem_generatedBy_iff (G := G) (x := c)).mp hc
    have ha0 : a ≠ 0 := by rintro rfl; exact hc0 (by simp)
    have hnorm : hammingNorm (a ᵥ* G) =
        (A.filter fun p : ℙ F (κ → F) ↦ a ⬝ᵥ p.rep ≠ 0).card := by
      rw [hammingNorm, Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdot : (a ᵥ* G) p = a ⬝ᵥ p.1.rep := by
        simp [G, Matrix.vecMul, dotProduct]
      rw [hdot]
    rw [hnorm]
    exact htwo a ha0
  have hsrg := Matrix.isSRGWith_codeGraph hG hli hproj hwt
  simp only [Fintype.card_coe] at hsrg
  convert hsrg

end CodeAndSRG

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Non-degenerate concrete witness for `linearRepGraph`: in `PG(2, 2)` (`Fin 3 → ZMod 2`), the
oval `A` of `4` points with no three collinear yields `linearRepGraph A` on `8` vertices regular
of degree `4 * (2 - 1) = 4` (isomorphic to `K_{4,4}`, `SRG(8, 4, 0, 4)`). -/
theorem exists_linearRepGraph_srg_witness_zmod_two :
    ∃ (A : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)))
      (_ : DecidableRel (linearRepGraph (A : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))).Adj),
      A.card = 4 ∧
      (linearRepGraph (A : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))).IsRegularOfDegree 4 ∧
      (linearRepGraph (A : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))).IsSRGWith 8 4 0 4 := by
  classical
  let v : Fin 4 → (Fin 3 → ZMod 2) := ![
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 1, 1]
  ]
  have hv : ∀ i : Fin 4, v i ≠ 0 := by decide
  let f : Fin 4 → ℙ (ZMod 2) (Fin 3 → ZMod 2) := fun i ↦
    Projectivization.mk (ZMod 2) (v i) (hv i)
  have hf_inj : Function.Injective f := by
    intro i j h
    rw [Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hc1 : c = 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp at hc
        exact absurd hc.symm (hv i)
      · revert hc0; generalize c = x; decide +revert
    subst hc1
    rw [one_smul] at hc
    have hbij : ∀ a b : Fin 4, v a = v b → a = b := by decide
    exact hbij i j hc.symm
  let A : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Finset.univ.image f
  have hcard : A.card = 4 := by
    rw [Finset.card_image_of_injective _ hf_inj]
    rfl
  have hspan : Submodule.span (ZMod 2)
      {w : Fin 3 → ZMod 2 | ∃ p ∈ A, w ∈ p.submodule} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • v 0 + w 1 • v 1 + w 2 • v 2 := by
      ext k; fin_cases k <;> simp [v]
    rw [hw]
    have hmem_v : ∀ i : Fin 4, v i ∈ Submodule.span (ZMod 2)
        {w : Fin 3 → ZMod 2 | ∃ p ∈ A, w ∈ p.submodule} := by
      intro i
      refine Submodule.subset_span ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨1, one_smul _ _⟩
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem_v 0)) (Submodule.smul_mem _ _ (hmem_v 1)))
      (Submodule.smul_mem _ _ (hmem_v 2))
  have htwo : ∀ c : Fin 3 → ZMod 2, c ≠ 0 →
      (A.filter fun p : ℙ (ZMod 2) (Fin 3 → ZMod 2) ↦ c ⬝ᵥ p.rep ≠ 0).card = 2 ∨
      (A.filter fun p : ℙ (ZMod 2) (Fin 3 → ZMod 2) ↦ c ⬝ᵥ p.rep ≠ 0).card = 4 := by
    intro c hc0
    have hdot : ∀ i : Fin 4, c ⬝ᵥ (f i).rep ≠ 0 ↔ c ⬝ᵥ v i ≠ 0 := by
      intro i
      have hrep := Projectivization.mk_rep (f i)
      rw [Projectivization.mk_eq_mk_iff'] at hrep
      obtain ⟨u, hu⟩ := hrep
      have hu1 : u = 1 := by
        rcases eq_or_ne u 0 with rfl | hu0
        · simp at hu
          exact absurd hu.symm (f i).rep_ne_zero
        · revert hu0; generalize u = x; decide +revert
      subst hu1
      rw [one_smul] at hu
      rw [hu]
    have hcard_eq : (A.filter fun p : ℙ (ZMod 2) (Fin 3 → ZMod 2) ↦ c ⬝ᵥ p.rep ≠ 0).card =
        (Finset.univ.filter fun i : Fin 4 ↦ c ⬝ᵥ v i ≠ 0).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdot i
    rw [hcard_eq]
    have hc_cases : ∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        (Finset.univ.filter fun i : Fin 4 ↦ c ⬝ᵥ v i ≠ 0).card = 2 ∨
        (Finset.univ.filter fun i : Fin 4 ↦ c ⬝ᵥ v i ≠ 0).card = 4 := by
      decide
    exact hc_cases c hc0
  have hreg : (linearRepGraph (A : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)))).IsRegularOfDegree 4 := by
    have hr := isRegularOfDegree_linearRepGraph A
    rwa [hcard, ZMod.card 2] at hr
  have hsrg := linearRepGraph_twoWeight_isSRGWith A hspan (w₁ := 2) (w₂ := 4) (by decide) htwo
  rw [hcard, ZMod.card 2, Fintype.card_fin] at hsrg
  have hlam : Matrix.calderbankKantorLambda 2 4 2 4 = 0 := by
    decide
  have hmu : Matrix.calderbankKantorMu 2 4 2 4 = 4 := by
    decide
  rw [hlam, hmu] at hsrg
  exact ⟨A, inferInstance, hcard, hreg, hsrg⟩

end Witnesses

end SimpleGraph

end
