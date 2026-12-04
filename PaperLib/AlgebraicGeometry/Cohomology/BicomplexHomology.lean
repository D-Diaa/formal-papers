module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# First-Quadrant Cochain Bicomplexes and Column-Filtered Quasi-Isomorphisms

This module develops concrete first-quadrant cochain bicomplexes of `R`-modules and their total
complexes, providing the homological engine for the Deligne–Illusie splitting.

## Main declarations

* `CochainBicomplex`: concrete first-quadrant cochain bicomplex with commuting horizontal
  (`p → p + 1`) and vertical (`q → q + 1`) differentials, columns `K.col p`, rows `K.row q`, and
  total complex `K.total`.
* `CochainBicomplex.FilteredTotalHom`: a column-filtered chain map `Ψ : K.total ⟶ L.total` with
  diagonal column maps `diag p : K.col p ⟶ L.col p`.
* `CochainBicomplex.quasiIso_of_filteredTotalHom`: if `Ψ.diag p` is a quasi-isomorphism for all
  `p`, then `Ψ.hom` is a quasi-isomorphism.
* `CochainBicomplex.subsingleton_homology_total_of_rows`: if `H^p(K.row q) = 0` for all
  `p + q = n`, then `H^n(K.total) = 0`.
* `CochainBicomplex.subsingleton_homology_row_of_subsingleton_homology_total_of_dv_zero`: when all
  vertical differentials vanish, `H^{p + q}(K.total) = 0` implies `H^p(K.row q) = 0`.
* `CochainBicomplex.singleZeroZero`, `CochainBicomplex.nontrivial_totalX_zero_singleZeroZero`,
  `CochainBicomplex.nontrivial_homology_zero_singleZeroZero`: concrete `[Nontrivial]` bicomplex
  witness concentrated at `(0, 0)` over any nontrivial commutative ring `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Cohomology.BicomplexHomology

/-- A concrete first-quadrant cochain bicomplex of `R`-modules with commuting horizontal
(`p → p + 1`) and vertical (`q → q + 1`) differentials. -/
structure CochainBicomplex (R : Type u) [CommRing R] where
  /-- The `(p, q)`-term. -/
  X : ℕ → ℕ → ModuleCat.{u} R
  /-- Horizontal differential `X p q ⟶ X (p + 1) q`. -/
  dh : ∀ p q, X p q ⟶ X (p + 1) q
  /-- Vertical differential `X p q ⟶ X p (q + 1)`. -/
  dv : ∀ p q, X p q ⟶ X p (q + 1)
  /-- Horizontal differentials square to zero. -/
  dh_comp_dh : ∀ p q, dh p q ≫ dh (p + 1) q = 0
  /-- Vertical differentials square to zero. -/
  dv_comp_dv : ∀ p q, dv p q ≫ dv p (q + 1) = 0
  /-- Horizontal and vertical differentials commute. -/
  dh_comp_dv : ∀ p q, dh p q ≫ dv (p + 1) q = dv p q ≫ dh p (q + 1)

variable {R : Type u} [CommRing R]

private lemma sc_next_eq (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' (rfl : n + 1 = n + 1)

private lemma sc_prev_succ_eq (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  (ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1)

private lemma d_comp_XIsoOfEq_hom (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ}
    (hk : k = j) : C.d i k ≫ (C.XIsoOfEq hk).hom = C.d i j := by
  subst hk
  simp

private lemma XIsoOfEq_hom_comp_d (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ}
    (hk : i = k) : (C.XIsoOfEq hk).hom ≫ C.d k j = C.d i j := by
  subst hk
  simp

namespace CochainBicomplex

variable (K : CochainBicomplex R)

/-- The `p`-th column of `K`, with vertical differentials. -/
abbrev col (p : ℕ) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun q ↦ K.X p q) (fun q ↦ K.dv p q) (fun q ↦ K.dv_comp_dv p q)

/-- The `q`-th row of `K`, with horizontal differentials. -/
abbrev row (q : ℕ) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun p ↦ K.X p q) (fun p ↦ K.dh p q) (fun p ↦ K.dh_comp_dh p q)

/-- Degree-`n` term of the total complex of `K`: families of elements at all `(p, q)` with
`p + q = n`. -/
abbrev totalX (n : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (∀ p q : ℕ, PLift (p + q = n) → K.X p q)

/-- Componentwise formula for the total differential on a first-quadrant bicomplex. -/
def totalDFun (n : ℕ) (x : K.totalX n) :
    ∀ p q : ℕ, PLift (p + q = n + 1) → K.X p q
  | 0, 0, h => by have := h.down; omega
  | 0, q + 1, h => K.dv 0 q (x 0 q ⟨by have := h.down; omega⟩)
  | p + 1, 0, h => K.dh p 0 (x p 0 ⟨by have := h.down; omega⟩)
  | p + 1, q + 1, h =>
      K.dh p (q + 1) (x p (q + 1) ⟨by have := h.down; omega⟩) +
        (-1 : R) ^ (p + 1) • K.dv (p + 1) q (x (p + 1) q ⟨by have := h.down; omega⟩)

/-- The total differential `d_Tot : totalX n ⟶ totalX (n + 1)` with Koszul sign `(-1)^p` on the
vertical differential. -/
def totalD (n : ℕ) : K.totalX n ⟶ K.totalX (n + 1) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ K.totalDFun n x
      map_add' := fun x y ↦ by
        funext p q h
        cases p <;> cases q
        · have := h.down; omega
        · simp only [totalDFun, Pi.add_apply, map_add]
        · simp only [totalDFun, Pi.add_apply, map_add]
        · simp only [totalDFun, Pi.add_apply, map_add, smul_add]
          abel
      map_smul' := fun r x ↦ by
        funext p q h
        cases p <;> cases q
        · have := h.down; omega
        · simp only [totalDFun, Pi.smul_apply, map_smul, RingHom.id_apply]
        · simp only [totalDFun, Pi.smul_apply, map_smul, RingHom.id_apply]
        · simp only [totalDFun, Pi.smul_apply, map_smul, smul_add, RingHom.id_apply]
          rw [smul_comm r] }

/-- Applying the linear map `(K.totalD n).hom` evaluates `K.totalDFun n`. -/
@[simp]
lemma totalD_hom_apply (n : ℕ) (x : K.totalX n) :
    (K.totalD n).hom x = K.totalDFun n x := rfl

/-- Consecutive total differentials compose to zero. -/
lemma totalD_comp_totalD (n : ℕ) : K.totalD n ≫ K.totalD (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x p q h
  change (K.totalD (n + 1)).hom ((K.totalD n).hom x) p q h = 0
  rw [totalD_hom_apply, totalD_hom_apply]
  have hdh : ∀ a b (z : K.X a b), K.dh (a + 1) b (K.dh a b z) = 0 := fun a b z ↦ by
    have h0 := congrArg (fun f ↦ f.hom z) (K.dh_comp_dh a b)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
    exact h0
  have hdv : ∀ a b (z : K.X a b), K.dv a (b + 1) (K.dv a b z) = 0 := fun a b z ↦ by
    have h0 := congrArg (fun f ↦ f.hom z) (K.dv_comp_dv a b)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
    exact h0
  have hcomm : ∀ a b (z : K.X a b),
      K.dv (a + 1) b (K.dh a b z) = K.dh a (b + 1) (K.dv a b z) := fun a b z ↦ by
    have h0 := congrArg (fun f ↦ f.hom z) (K.dh_comp_dv a b)
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h0
  have hd := h.down
  rcases p with _ | _ | p <;> rcases q with _ | _ | q
  · omega
  · omega
  · simp [totalDFun, hdv]
  · omega
  · simp [totalDFun, hcomm]
  · simp [totalDFun, hdv, hcomm]
  · simp [totalDFun, hdh]
  · simp [totalDFun, hdh, hcomm, pow_succ, neg_smul]
  · simp [totalDFun, hdh, hdv, hcomm, pow_succ, neg_smul]

/-- The total cochain complex `Tot(K)` of a first-quadrant cochain bicomplex `K`. -/
abbrev total : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of K.totalX K.totalD K.totalD_comp_totalD

private lemma total_d (n : ℕ) : K.total.d n (n + 1) = K.totalD n := by
  dsimp only [total]; rw [CochainComplex.of_d]

private lemma col_d (p q : ℕ) : (K.col p).d q (q + 1) = K.dv p q := by
  dsimp only [col]; rw [CochainComplex.of_d]

private lemma row_d (q p : ℕ) : (K.row q).d p (p + 1) = K.dh p q := by
  dsimp only [row]; rw [CochainComplex.of_d]

/-- The sub-bicomplex of columns `p ≥ 1`, with vertical differentials negated so that the total
differential matches `K.total` without sign changes. -/
def colsSucc : CochainBicomplex R where
  X p q := K.X (p + 1) q
  dh p q := K.dh (p + 1) q
  dv p q := -K.dv (p + 1) q
  dh_comp_dh p q := K.dh_comp_dh (p + 1) q
  dv_comp_dv p q := by simp [K.dv_comp_dv]
  dh_comp_dv p q := by simp [K.dh_comp_dv]

/-- The sub-bicomplex of rows `q ≥ 1`. -/
def rowsSucc : CochainBicomplex R where
  X p q := K.X p (q + 1)
  dh p q := K.dh p (q + 1)
  dv p q := K.dv p (q + 1)
  dh_comp_dh p q := K.dh_comp_dh p (q + 1)
  dv_comp_dv p q := K.dv_comp_dv p (q + 1)
  dh_comp_dv p q := K.dh_comp_dv p (q + 1)

/-- Shift a cochain complex on `ℕ` up by `1`, placing `0` in degree `0` and `C.X n` in degree
`n + 1`. -/
abbrev shiftUp1 (C : CochainComplex (ModuleCat.{u} R) ℕ) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun n ↦ match n with | 0 => ModuleCat.of R PUnit | n + 1 => C.X n)
    (fun n ↦ match n with | 0 => 0 | n + 1 => C.d n (n + 1))
    (fun n ↦ match n with
      | 0 => by simp
      | n + 1 => C.d_comp_d n (n + 1) (n + 2))

private lemma shiftUp1_d_succ (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (shiftUp1 C).d (n + 1) (n + 2) = C.d n (n + 1) := by
  change (shiftUp1 C).d (n + 1) ((n + 1) + 1) = _
  dsimp only [shiftUp1]
  rw [CochainComplex.of_d]

private lemma shiftUp1_d_zero (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    (shiftUp1 C).d 0 1 = 0 := by
  change (shiftUp1 C).d 0 (0 + 1) = _
  dsimp only [shiftUp1]
  rw [CochainComplex.of_d]

/-- Functoriality of `shiftUp1` on chain maps. -/
def shiftUp1Map {C D : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) :
    shiftUp1 C ⟶ shiftUp1 D :=
  CochainComplex.ofHom
    (fun n ↦ match n with | 0 => 0 | n + 1 => f.f n)
    (fun n ↦ match n with
      | 0 => by
        change (0 : (shiftUp1 C).X 0 ⟶ (shiftUp1 D).X 0) ≫ (shiftUp1 D).d 0 1 =
          (shiftUp1 C).d 0 1 ≫ (f.f 0 : (shiftUp1 C).X 1 ⟶ (shiftUp1 D).X 1)
        rw [shiftUp1_d_zero, shiftUp1_d_zero, comp_zero, zero_comp]
      | n + 1 => by
        change (f.f n : (shiftUp1 C).X (n + 1) ⟶ (shiftUp1 D).X (n + 1)) ≫
            (shiftUp1 D).d (n + 1) (n + 2) =
          (shiftUp1 C).d (n + 1) (n + 2) ≫
            (f.f (n + 1) : (shiftUp1 C).X (n + 2) ⟶ (shiftUp1 D).X (n + 2))
        rw [shiftUp1_d_succ, shiftUp1_d_succ, f.comm])

private lemma isZero_shiftUp1_homology_zero (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    IsZero ((shiftUp1 C).homology 0) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))

private lemma shortComplex_homologyMap_eq_of_τ₂_eq {S₁ S₂ : ShortComplex (ModuleCat.{u} R)}
    {φ ψ : S₁ ⟶ S₂} (h : φ.τ₂ = ψ.τ₂) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ := by
  have hcyc : ShortComplex.cyclesMap φ = ShortComplex.cyclesMap ψ := by
    rw [← cancel_mono S₂.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]
  rw [← cancel_epi S₁.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality, hcyc]

private def shiftUp1ScSuccHom (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (shiftUp1 C).sc (n + 1) ⟶ C.sc n where
  τ₁ := match n with
    | 0 => 0
    | m + 1 =>
      ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1)) ≪≫
        (C.XIsoOfEq (sc_prev_succ_eq m)).symm).hom
  τ₂ := 𝟙 (C.X n)
  τ₃ := ((shiftUp1 C).XIsoOfEq (sc_next_eq (n + 1)) ≪≫ (C.XIsoOfEq (sc_next_eq n)).symm).hom
  comm₁₂ := by
    cases n with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 1 = 0 := sc_prev_succ_eq 0
      have h1 : (shiftUp1 C).d ((ComplexShape.up ℕ).prev 1) 1 = 0 := by
        apply (cancel_epi ((shiftUp1 C).XIsoOfEq hp.symm).hom).mp
        rw [comp_zero]
        exact (XIsoOfEq_hom_comp_d (shiftUp1 C) (i := 0) (j := 1) hp.symm).trans
          (shiftUp1_d_zero C)
      change 0 ≫ (C.sc 0).f = (shiftUp1 C).d ((ComplexShape.up ℕ).prev 1) 1 ≫ 𝟙 (C.X 0)
      rw [zero_comp, h1, zero_comp]
    | succ m =>
      have hL : ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1))).inv ≫
          (shiftUp1 C).d ((ComplexShape.up ℕ).prev (m + 2)) (m + 2) = C.d m (m + 1) := by
        have h' := XIsoOfEq_hom_comp_d (shiftUp1 C) (i := m + 1) (j := m + 2)
          (sc_prev_succ_eq (m + 1)).symm
        rw [shiftUp1_d_succ] at h'
        exact h'
      have hR : (C.XIsoOfEq (sc_prev_succ_eq m)).inv ≫
          C.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) = C.d m (m + 1) :=
        XIsoOfEq_hom_comp_d C (i := m) (j := m + 1) (sc_prev_succ_eq m).symm
      change ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1))).hom ≫
          (C.XIsoOfEq (sc_prev_succ_eq m)).inv ≫
            C.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) =
        (shiftUp1 C).d ((ComplexShape.up ℕ).prev (m + 2)) (m + 2) ≫ 𝟙 (C.X (m + 1))
      rw [Category.comp_id, hR, ← hL, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  comm₂₃ := by
    symm
    change (shiftUp1 C).d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) ≫
      ((shiftUp1 C).XIsoOfEq (sc_next_eq (n + 1))).hom ≫
      (C.XIsoOfEq (sc_next_eq n)).inv = 𝟙 (C.X n) ≫ C.d n ((ComplexShape.up ℕ).next n)
    rw [Category.id_comp, ← Category.assoc, d_comp_XIsoOfEq_hom, shiftUp1_d_succ, Iso.comp_inv_eq]
    exact (d_comp_XIsoOfEq_hom C (sc_next_eq n)).symm

private def shiftUp1ScSuccInv (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    C.sc n ⟶ (shiftUp1 C).sc (n + 1) where
  τ₁ := match n with
    | 0 => 0
    | m + 1 =>
      (C.XIsoOfEq (sc_prev_succ_eq m) ≪≫
        ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1))).symm).hom
  τ₂ := 𝟙 (C.X n)
  τ₃ := (C.XIsoOfEq (sc_next_eq n) ≪≫ ((shiftUp1 C).XIsoOfEq (sc_next_eq (n + 1))).symm).hom
  comm₁₂ := by
    cases n with
    | zero =>
      have h0 : (C.sc 0).f = 0 := C.shape _ 0 (by simp [ComplexShape.up])
      rw [zero_comp, h0, zero_comp]
    | succ m =>
      have hL : (C.XIsoOfEq (sc_prev_succ_eq m)).inv ≫
          C.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) = C.d m (m + 1) :=
        XIsoOfEq_hom_comp_d C (i := m) (j := m + 1) (sc_prev_succ_eq m).symm
      have hR : ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1))).inv ≫
          (shiftUp1 C).d ((ComplexShape.up ℕ).prev (m + 2)) (m + 2) = C.d m (m + 1) := by
        have h' := XIsoOfEq_hom_comp_d (shiftUp1 C) (i := m + 1) (j := m + 2)
          (sc_prev_succ_eq (m + 1)).symm
        rw [shiftUp1_d_succ] at h'
        exact h'
      change (C.XIsoOfEq (sc_prev_succ_eq m)).hom ≫
        ((shiftUp1 C).XIsoOfEq (sc_prev_succ_eq (m + 1))).inv ≫
          (shiftUp1 C).d ((ComplexShape.up ℕ).prev (m + 2)) (m + 2) =
        C.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) ≫ 𝟙 (C.X (m + 1))
      rw [Category.comp_id, hR, ← hL, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  comm₂₃ := by
    symm
    change C.d n ((ComplexShape.up ℕ).next n) ≫ (C.XIsoOfEq (sc_next_eq n)).hom ≫
      ((shiftUp1 C).XIsoOfEq (sc_next_eq (n + 1))).inv =
      𝟙 (C.X n) ≫ (shiftUp1 C).d (n + 1) ((ComplexShape.up ℕ).next (n + 1))
    rw [Category.id_comp, ← Category.assoc, d_comp_XIsoOfEq_hom, Iso.comp_inv_eq,
      d_comp_XIsoOfEq_hom, shiftUp1_d_succ]

private def shiftUp1HomologySuccIso (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (shiftUp1 C).homology (n + 1) ≅ C.homology n where
  hom := ShortComplex.homologyMap (shiftUp1ScSuccHom C n)
  inv := ShortComplex.homologyMap (shiftUp1ScSuccInv C n)
  hom_inv_id := by
    change ShortComplex.homologyMap (shiftUp1ScSuccHom C n) ≫
      ShortComplex.homologyMap (shiftUp1ScSuccInv C n) = 𝟙 ((shiftUp1 C).sc (n + 1)).homology
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_id]
    refine shortComplex_homologyMap_eq_of_τ₂_eq ?_
    simp [shiftUp1ScSuccHom, shiftUp1ScSuccInv]
  inv_hom_id := by
    change ShortComplex.homologyMap (shiftUp1ScSuccInv C n) ≫
      ShortComplex.homologyMap (shiftUp1ScSuccHom C n) = 𝟙 (C.sc n).homology
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_id]
    refine shortComplex_homologyMap_eq_of_τ₂_eq ?_
    simp [shiftUp1ScSuccHom, shiftUp1ScSuccInv]

private lemma shiftUp1HomologySuccIso_naturality {C D : CochainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) (n : ℕ) :
    HomologicalComplex.homologyMap (shiftUp1Map f) (n + 1) ≫
        (shiftUp1HomologySuccIso D n).hom =
      (shiftUp1HomologySuccIso C n).hom ≫ HomologicalComplex.homologyMap f n := by
  change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map (shiftUp1Map f)) ≫
    ShortComplex.homologyMap (shiftUp1ScSuccHom D n) =
    ShortComplex.homologyMap (shiftUp1ScSuccHom C n) ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f)
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  refine shortComplex_homologyMap_eq_of_τ₂_eq ?_
  simp [shiftUp1Map, shiftUp1ScSuccHom]

/-- Inclusion of `shiftUp1 K.colsSucc.total` into `K.total`. -/
def colSuccIncl : shiftUp1 K.colsSucc.total ⟶ K.total :=
  let incl : ∀ n, (shiftUp1 K.colsSucc.total).X n ⟶ K.total.X n := fun n ↦
    match n with
    | 0 => 0
    | n + 1 => ModuleCat.ofHom
      { toFun := fun x p q h ↦ match p, h with
          | 0, _ => 0
          | p + 1, h => x p q ⟨by have := h.down; omega⟩
        map_add' := fun x y ↦ by
          funext p q h
          cases p with
          | zero => exact (add_zero 0).symm
          | succ p => rfl
        map_smul' := fun r x ↦ by
          funext p q h
          cases p with
          | zero => exact (smul_zero r).symm
          | succ p => rfl }
  CochainComplex.ofHom incl (fun n ↦ match n with
    | 0 => by
      change (0 : (shiftUp1 K.colsSucc.total).X 0 ⟶ K.total.X 0) ≫ K.total.d 0 1 =
        (shiftUp1 K.colsSucc.total).d 0 1 ≫ incl 1
      rw [shiftUp1_d_zero, zero_comp, zero_comp]
    | n + 1 => by
      apply ModuleCat.hom_ext
      ext x p q h
      have hdK : K.total.d (n + 1) (n + 2) = K.totalD (n + 1) := K.total_d (n + 1)
      have hcomp : (shiftUp1 K.colsSucc.total).d (n + 1) (n + 2) =
          K.colsSucc.totalD n := by
        rw [shiftUp1_d_succ]
        exact K.colsSucc.total_d n
      change ((K.total.d (n + 1) (n + 2)).hom ((incl (n + 1)).hom x)) p q h =
        (((shiftUp1 K.colsSucc.total).d (n + 1) (n + 2) ≫ incl (n + 2)).hom x) p q h
      rw [hdK, hcomp]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [totalD_hom_apply, totalD_hom_apply]
      have hd := h.down
      have hincl0 : ∀ (m : ℕ) (z : (shiftUp1 K.colsSucc.total).X (m + 1)) (q' : ℕ) h',
          ((incl (m + 1)).hom z) 0 q' h' = 0 := fun _ _ _ _ ↦ rfl
      have hinclS : ∀ (m : ℕ) (z : (shiftUp1 K.colsSucc.total).X (m + 1)) (p' q' : ℕ) h',
          ((incl (m + 1)).hom z) (p' + 1) q' h' = z p' q' ⟨by have := h'.down; omega⟩ :=
        fun _ _ _ _ _ ↦ rfl
      rcases p with _ | _ | p <;> rcases q with _ | q
      · omega
      · dsimp only [totalDFun]
        rw [hincl0, hincl0, map_zero]
      · omega
      · dsimp only [totalDFun]
        rw [hinclS, hincl0, hinclS, map_zero]
        let v : K.X 1 q := x 0 q ⟨by omega⟩
        change (0 : K.X 1 (q + 1)) + (-1 : R) ^ 1 • (K.dv 1 q).hom v = (-K.dv 1 q).hom v
        rw [zero_add, pow_one, neg_one_smul, ModuleCat.hom_neg, LinearMap.neg_apply]
      · dsimp only [totalDFun]
        rw [hinclS, hinclS]
        rfl
      · dsimp only [totalDFun]
        rw [hinclS, hinclS, hinclS]
        let u : K.X (p + 1) (q + 1) := x p (q + 1) ⟨by omega⟩
        let v : K.X (p + 2) q := x (p + 1) q ⟨by omega⟩
        change (K.dh (p + 1) (q + 1)).hom u + (-1 : R) ^ (p + 2) • (K.dv (p + 2) q).hom v =
          (K.dh (p + 1) (q + 1)).hom u + (-1 : R) ^ (p + 1) • (-K.dv (p + 2) q).hom v
        rw [ModuleCat.hom_neg, LinearMap.neg_apply, smul_neg, pow_succ, mul_neg_one, neg_smul])

/-- Projection of `K.total` onto column `0`. -/
def colZeroProj : K.total ⟶ K.col 0 :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      { toFun := fun x ↦ x 0 n ⟨zero_add n⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      have hd1 : K.total.d n (n + 1) = K.totalD n := K.total_d n
      have hd2 : (K.col 0).d n (n + 1) = K.dv 0 n := K.col_d 0 n
      change ((K.col 0).d n (n + 1)).hom (x 0 n ⟨zero_add n⟩) =
        ((K.total.d n (n + 1)).hom x) 0 (n + 1) ⟨zero_add (n + 1)⟩
      rw [hd1, hd2, totalD_hom_apply]
      rfl)

/-- The composition `K.colSuccIncl ≫ K.colZeroProj` vanishes. -/
lemma colSuccIncl_comp_colZeroProj : K.colSuccIncl ≫ K.colZeroProj = 0 := by
  ext n : 1
  cases n with
  | zero =>
    change (0 : (shiftUp1 K.colsSucc.total).X 0 ⟶ K.total.X 0) ≫ K.colZeroProj.f 0 = 0
    rw [zero_comp]
  | succ n =>
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The short exact sequence `0 → shiftUp1 (Tot (colsSucc K)) → Tot K → col 0 → 0`. -/
abbrev colZeroShortComplex : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk K.colSuccIncl K.colZeroProj K.colSuccIncl_comp_colZeroProj

private lemma colZeroShortComplex_shortExact : K.colZeroShortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  cases n with
  | zero =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro x
      constructor
      · intro hx
        refine ⟨(PUnit.unit : ModuleCat.of R PUnit), ?_⟩
        funext p q h
        have hd := h.down
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
        exact hx.symm
      · rintro ⟨w, rfl⟩
        rfl
    · rw [ModuleCat.mono_iff_injective]
      intro a b _
      exact @Subsingleton.elim PUnit _ a b
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      refine ⟨fun p q h ↦ match p, q, h with
        | 0, 0, _ => y
        | _ + 1, _, h => (by have := h.down; omega)
        | 0, _ + 1, h => (by have := h.down; omega), rfl⟩
  | succ n =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro x
      constructor
      · intro hx
        refine ⟨fun p q h ↦ x (p + 1) q ⟨by have := h.down; omega⟩, ?_⟩
        funext p q h
        have hd := h.down
        cases p with
        | zero =>
          obtain rfl : q = n + 1 := by omega
          exact hx.symm
        | succ p => rfl
      · rintro ⟨_, rfl⟩
        rfl
    · rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      funext p q h
      exact congrFun (congrFun (congrFun hxy (p + 1)) q) ⟨by have := h.down; omega⟩
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      refine ⟨fun p q h ↦ match p, q, h with
        | 0, q, h =>
            cast (congrArg (fun a ↦ (K.X 0 a : Type u)) (by have := h.down; omega : n + 1 = q)) y
        | _ + 1, _, _ => 0, ?_⟩
      rfl

/-- A column-filtered chain map `Ψ : K.total ⟶ L.total` between total complexes of first-quadrant
cochain bicomplexes: it preserves the column filtration `p ≥ r` and induces prescribed diagonal
column maps `diag p : K.col p ⟶ L.col p`. -/
structure FilteredTotalHom (K L : CochainBicomplex R) where
  /-- The underlying chain map on total complexes. -/
  hom : K.total ⟶ L.total
  /-- The diagonal chain map on each column `p`. -/
  diag : ∀ p, K.col p ⟶ L.col p
  /-- Preservation of the column filtration: vanishing for `p < r` is preserved. -/
  hfilt : ∀ n (x : K.totalX n) r, (∀ p q h, p < r → x p q h = 0) →
    ∀ p q h, p < r → (hom.f n).hom x p q h = 0
  /-- Action on the leading column: if `x` vanishes for `p' < p`, then the `(p, q)`-component of
  `hom x` is `(diag p).f q (x p q)`. -/
  hdiag : ∀ n (x : K.totalX n) p q (h : PLift (p + q = n)),
    (∀ p' q' h', p' < p → x p' q' h' = 0) →
    (hom.f n).hom x p q h = ((diag p).f q).hom (x p q h)

/-- Restrict a column-filtered map `Ψ : K.total ⟶ L.total` to `colsSucc`. -/
def FilteredTotalHom.colsSucc {K L : CochainBicomplex R} (Ψ : FilteredTotalHom K L) :
    FilteredTotalHom K.colsSucc L.colsSucc where
  hom := CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      { toFun := fun x p q h ↦
          (Ψ.hom.f (n + 1)).hom ((K.colSuccIncl.f (n + 1)).hom x) (p + 1) q
            ⟨by have := h.down; omega⟩
        map_add' := fun x y ↦ by funext p q h; rw [map_add, map_add]; rfl
        map_smul' := fun r x ↦ by funext p q h; rw [map_smul, map_smul]; rfl })
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x p q h
      have hcomm1 := congrArg (fun f ↦ f.hom x) (K.colSuccIncl.comm (n + 1) (n + 2))
      have hcomm2 := congrArg (fun f ↦ f.hom ((K.colSuccIncl.f (n + 1)).hom x))
        (Ψ.hom.comm (n + 1) (n + 2))
      have h0 : (Ψ.hom.f (n + 1)).hom ((K.colSuccIncl.f (n + 1)).hom x) 0 (n + 1)
          ⟨zero_add (n + 1)⟩ = 0 :=
        Ψ.hfilt (n + 1) _ 1
          (fun p' q' h' hp' ↦ by
            obtain rfl : p' = 0 := by omega
            rfl)
          0 (n + 1) ⟨zero_add (n + 1)⟩ (by omega)
      have hd := h.down
      have hdL1 : L.colsSucc.total.d n (n + 1) = L.colsSucc.totalD n := L.colsSucc.total_d n
      have hdL2 : L.total.d (n + 1) (n + 2) = L.totalD (n + 1) := L.total_d (n + 1)
      let y : L.colsSucc.totalX n := fun p' q' h' ↦
        (Ψ.hom.f (n + 1)).hom ((K.colSuccIncl.f (n + 1)).hom x)
          (p' + 1) q' ⟨by have := h'.down; omega⟩
      have hlhs : ((L.colsSucc.total.d n (n + 1)).hom y) p q h =
        ((L.total.d (n + 1) (n + 2)).hom
          ((Ψ.hom.f (n + 1)).hom ((K.colSuccIncl.f (n + 1)).hom x))) (p + 1) q
            ⟨by omega⟩ := by
        rw [hdL1, hdL2, totalD_hom_apply, totalD_hom_apply]
        rcases p with _ | p <;> rcases q with _ | q
        · omega
        · obtain rfl : q = n := by omega
          let z : L.totalX (q + 1) := (Ψ.hom.f (q + 1)).hom ((K.colSuccIncl.f (q + 1)).hom x)
          have hz0 : z 0 (q + 1) ⟨zero_add (q + 1)⟩ = 0 := h0
          change (-L.dv 1 q).hom (z 1 q ⟨by omega⟩) =
            (L.dh 0 (q + 1)).hom (z 0 (q + 1) ⟨zero_add (q + 1)⟩) +
              (-1 : R) ^ 1 • (L.dv 1 q).hom (z 1 q ⟨by omega⟩)
          rw [hz0, map_zero, zero_add, pow_one, neg_one_smul, ModuleCat.hom_neg,
            LinearMap.neg_apply]
        · dsimp [y, totalDFun, CochainBicomplex.colsSucc]
        · dsimp [y, totalDFun, CochainBicomplex.colsSucc]
          simp [pow_succ, neg_smul, smul_neg]
      change ((L.colsSucc.total.d n (n + 1)).hom y) p q h = _
      rw [hlhs]
      have hcomm1' : (K.colSuccIncl.f (n + 2)).hom ((K.colsSucc.total.d n (n + 1)).hom x) =
          (K.total.d (n + 1) (n + 2)).hom ((K.colSuccIncl.f (n + 1)).hom x) := by
        rw [shiftUp1_d_succ] at hcomm1
        simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using hcomm1.symm
      have hcomm2' : ((L.total.d (n + 1) (n + 2)).hom
            ((Ψ.hom.f (n + 1)).hom ((K.colSuccIncl.f (n + 1)).hom x))) =
          (Ψ.hom.f (n + 2)).hom ((K.total.d (n + 1) (n + 2)).hom
            ((K.colSuccIncl.f (n + 1)).hom x)) := by
        simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using hcomm2
      rw [hcomm2', ← hcomm1']
      rfl)
  diag p := CochainComplex.ofHom
    (fun q ↦ (Ψ.diag (p + 1)).f q)
    (fun q ↦ by
      have hc := (Ψ.diag (p + 1)).comm q (q + 1)
      have hdK : (K.col (p + 1)).d q (q + 1) = K.dv (p + 1) q := K.col_d (p + 1) q
      have hdL : (L.col (p + 1)).d q (q + 1) = L.dv (p + 1) q := L.col_d (p + 1) q
      have hdK' : (K.colsSucc.col p).d q (q + 1) = -K.dv (p + 1) q := K.colsSucc.col_d p q
      have hdL' : (L.colsSucc.col p).d q (q + 1) = -L.dv (p + 1) q := L.colsSucc.col_d p q
      rw [hdK, hdL] at hc
      apply ModuleCat.hom_ext
      ext x
      let y : K.X (p + 1) q := x
      have hcx : (L.dv (p + 1) q).hom (((Ψ.diag (p + 1)).f q).hom y) =
          ((Ψ.diag (p + 1)).f (q + 1)).hom ((K.dv (p + 1) q).hom y) := by
        simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using congrArg (fun f ↦ f.hom y) hc
      rw [hdK', hdL']
      change (-L.dv (p + 1) q).hom (((Ψ.diag (p + 1)).f q).hom y) =
        ((Ψ.diag (p + 1)).f (q + 1)).hom ((-K.dv (p + 1) q).hom y)
      rw [ModuleCat.hom_neg, ModuleCat.hom_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        map_neg, hcx])
  hfilt n x r hx p q h hp :=
    Ψ.hfilt (n + 1) ((K.colSuccIncl.f (n + 1)).hom x) (r + 1)
      (fun p' q' h' hp' ↦ by
        cases p' with
        | zero => rfl
        | succ p' => exact hx p' q' ⟨by have := h'.down; omega⟩ (by omega))
      (p + 1) q ⟨by have := h.down; omega⟩ (by omega)
  hdiag n x p q h hx :=
    Ψ.hdiag (n + 1) ((K.colSuccIncl.f (n + 1)).hom x) (p + 1) q ⟨by have := h.down; omega⟩
      (fun p' q' h' hp' ↦ by
        cases p' with
        | zero => rfl
        | succ p' => exact hx p' q' ⟨by have := h'.down; omega⟩ (by omega))

/-- Sign isomorphism between `K.col (p + 1)` and `K.colsSucc.col p` (whose differentials are
negated). -/
private def colColsSuccIso (K : CochainBicomplex R) (p : ℕ) :
    K.col (p + 1) ≅ K.colsSucc.col p where
  hom := CochainComplex.ofHom
    (fun q ↦ ModuleCat.ofHom
      { toFun := fun x ↦ (-1 : R) ^ q • x
        map_add' := fun x y ↦ smul_add _ x y
        map_smul' := fun r x ↦ by
          change (-1 : R) ^ q • (r • x) = r • ((-1 : R) ^ q • x)
          rw [smul_comm] })
    (fun q ↦ by
      apply ModuleCat.hom_ext
      ext x
      let y : K.X (p + 1) q := x
      have hd1 : (K.col (p + 1)).d q (q + 1) = K.dv (p + 1) q := K.col_d (p + 1) q
      have hd2 : (K.colsSucc.col p).d q (q + 1) = -K.dv (p + 1) q := K.colsSucc.col_d p q
      change ((K.colsSucc.col p).d q (q + 1)).hom ((-1 : R) ^ q • x) =
        (-1 : R) ^ (q + 1) • ((K.col (p + 1)).d q (q + 1)).hom x
      rw [hd1, hd2]
      change (-K.dv (p + 1) q).hom ((-1 : R) ^ q • y) =
        (-1 : R) ^ (q + 1) • (K.dv (p + 1) q).hom y
      rw [ModuleCat.hom_neg, LinearMap.neg_apply, map_smul, pow_succ, mul_neg_one, neg_smul])
  inv := CochainComplex.ofHom
    (fun q ↦ ModuleCat.ofHom
      { toFun := fun x ↦ (-1 : R) ^ q • x
        map_add' := fun x y ↦ smul_add _ x y
        map_smul' := fun r x ↦ by
          change (-1 : R) ^ q • (r • x) = r • ((-1 : R) ^ q • x)
          rw [smul_comm] })
    (fun q ↦ by
      apply ModuleCat.hom_ext
      ext x
      let y : K.X (p + 1) q := x
      have hd1 : (K.col (p + 1)).d q (q + 1) = K.dv (p + 1) q := K.col_d (p + 1) q
      have hd2 : (K.colsSucc.col p).d q (q + 1) = -K.dv (p + 1) q := K.colsSucc.col_d p q
      change ((K.col (p + 1)).d q (q + 1)).hom ((-1 : R) ^ q • x) =
        (-1 : R) ^ (q + 1) • ((K.colsSucc.col p).d q (q + 1)).hom x
      rw [hd1, hd2]
      change (K.dv (p + 1) q).hom ((-1 : R) ^ q • y) =
        (-1 : R) ^ (q + 1) • (-K.dv (p + 1) q).hom y
      rw [ModuleCat.hom_neg, LinearMap.neg_apply, map_smul, pow_succ, mul_neg_one,
        neg_smul, smul_neg, neg_neg])
  hom_inv_id := by
    ext q : 1
    apply ModuleCat.hom_ext
    ext x
    change (-1 : R) ^ q • ((-1 : R) ^ q • x) = x
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  inv_hom_id := by
    ext q : 1
    apply ModuleCat.hom_ext
    ext x
    change (-1 : R) ^ q • ((-1 : R) ^ q • x) = x
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

private lemma quasiIso_colsSucc_diag {K L : CochainBicomplex R} (Ψ : FilteredTotalHom K L)
    (p : ℕ) [hqi : QuasiIso (Ψ.diag (p + 1))] : QuasiIso (Ψ.colsSucc.diag p) := by
  have hnat : (colColsSuccIso K p).hom ≫ Ψ.colsSucc.diag p =
      Ψ.diag (p + 1) ≫ (colColsSuccIso L p).hom := by
    ext q : 1
    apply ModuleCat.hom_ext
    ext x
    change ((Ψ.diag (p + 1)).f q).hom ((-1 : R) ^ q • x) =
      (-1 : R) ^ q • ((Ψ.diag (p + 1)).f q).hom x
    exact map_smul _ _ _
  have heq : Ψ.colsSucc.diag p =
      (colColsSuccIso K p).inv ≫ Ψ.diag (p + 1) ≫
        (colColsSuccIso L p).hom := by
    rw [← hnat, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

private def colZeroShortComplexMap {K L : CochainBicomplex R} (Ψ : FilteredTotalHom K L) :
    K.colZeroShortComplex ⟶ L.colZeroShortComplex where
  τ₁ := shiftUp1Map Ψ.colsSucc.hom
  τ₂ := Ψ.hom
  τ₃ := Ψ.diag 0
  comm₁₂ := by
    ext n : 1
    cases n with
    | zero =>
      change (0 : (shiftUp1 K.colsSucc.total).X 0 ⟶ (shiftUp1 L.colsSucc.total).X 0) ≫
          L.colSuccIncl.f 0 =
        K.colSuccIncl.f 0 ≫ Ψ.hom.f 0
      change (0 : (shiftUp1 K.colsSucc.total).X 0 ⟶ (shiftUp1 L.colsSucc.total).X 0) ≫
          (0 : (shiftUp1 L.colsSucc.total).X 0 ⟶ L.total.X 0) =
        (0 : (shiftUp1 K.colsSucc.total).X 0 ⟶ K.total.X 0) ≫ Ψ.hom.f 0
      rw [zero_comp, zero_comp]
    | succ n =>
      apply ModuleCat.hom_ext
      ext x p q h
      cases p with
      | zero =>
        exact (Ψ.hfilt (n + 1) ((K.colSuccIncl.f (n + 1)).hom x) 1
          (fun p' q' h' hp' ↦ by
            obtain rfl : p' = 0 := by omega
            rfl)
          0 q h (by omega)).symm
      | succ p => rfl
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext x
    exact Ψ.hdiag n x 0 n ⟨zero_add n⟩ (fun p' _ _ hp' ↦ (Nat.not_lt_zero p' hp').elim)

private lemma quasiIso_filteredTotalHom_aux (Q : ℕ) :
    ∀ {K L : CochainBicomplex R} (Ψ : FilteredTotalHom K L),
      (∀ p, QuasiIso (Ψ.diag p)) →
        (∀ m < Q, IsIso (HomologicalComplex.homologyMap Ψ.hom m)) ∧
          Mono (HomologicalComplex.homologyMap Ψ.hom Q) := by
  induction Q with
  | zero =>
    intro K L Ψ hΨ
    have _ : QuasiIso (colZeroShortComplexMap Ψ).τ₃ := hΨ 0
    refine ⟨fun m hm ↦ (Nat.not_lt_zero m hm).elim, ?_⟩
    refine HomologicalComplex.HomologySequence.mono_homologyMap_τ₂
      (colZeroShortComplexMap Ψ) K.colZeroShortComplex_shortExact
      L.colZeroShortComplex_shortExact 0 (fun i hi ↦ by simp [ComplexShape.up] at hi) ?_
      inferInstance
    exact (isZero_shiftUp1_homology_zero K.colsSucc.total).mono _
  | succ Q ih =>
    intro K L Ψ hΨ
    have _ : QuasiIso (colZeroShortComplexMap Ψ).τ₃ := hΨ 0
    obtain ⟨ih₁, ih₂⟩ := ih Ψ.colsSucc (fun p ↦ by
      have _ : QuasiIso (Ψ.diag (p + 1)) := hΨ (p + 1)
      exact quasiIso_colsSucc_diag Ψ p)
    have hτ₁_iso : ∀ m ≤ Q,
        IsIso (HomologicalComplex.homologyMap (colZeroShortComplexMap Ψ).τ₁ m) := by
      intro m hm
      cases m with
      | zero =>
        exact IsZero.isIso (isZero_shiftUp1_homology_zero K.colsSucc.total)
          (isZero_shiftUp1_homology_zero L.colsSucc.total) _
      | succ m =>
        have _ : IsIso (HomologicalComplex.homologyMap Ψ.colsSucc.hom m) := ih₁ m (by omega)
        have hnat := shiftUp1HomologySuccIso_naturality Ψ.colsSucc.hom m
        have heq : HomologicalComplex.homologyMap (colZeroShortComplexMap Ψ).τ₁ (m + 1) =
            (shiftUp1HomologySuccIso K.colsSucc.total m).hom ≫
              HomologicalComplex.homologyMap Ψ.colsSucc.hom m ≫
              (shiftUp1HomologySuccIso L.colsSucc.total m).inv := by
          change HomologicalComplex.homologyMap (shiftUp1Map Ψ.colsSucc.hom) (m + 1) = _
          rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [heq]
        infer_instance
    have hτ₁_mono : ∀ m ≤ Q + 1, Mono (HomologicalComplex.homologyMap
        (colZeroShortComplexMap Ψ).τ₁ m) := by
      intro m hm
      rcases hm.lt_or_eq with hm | rfl
      · have _ := hτ₁_iso m (by omega)
        infer_instance
      · have hnat := shiftUp1HomologySuccIso_naturality Ψ.colsSucc.hom Q
        have heq : HomologicalComplex.homologyMap (colZeroShortComplexMap Ψ).τ₁ (Q + 1) =
            (shiftUp1HomologySuccIso K.colsSucc.total Q).hom ≫
              HomologicalComplex.homologyMap Ψ.colsSucc.hom Q ≫
              (shiftUp1HomologySuccIso L.colsSucc.total Q).inv := by
          change HomologicalComplex.homologyMap (shiftUp1Map Ψ.colsSucc.hom) (Q + 1) = _
          rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [heq]
        have _ := ih₂
        exact mono_comp _ _
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · refine HomologicalComplex.HomologySequence.isIso_homologyMap_τ₂
        (colZeroShortComplexMap Ψ) K.colZeroShortComplex_shortExact
        L.colZeroShortComplex_shortExact m
        (fun _ _ ↦ inferInstance) (hτ₁_iso m (by omega)) inferInstance
        (fun k hk ↦ hτ₁_mono k (by change m + 1 = k at hk; omega))
    · exact HomologicalComplex.HomologySequence.mono_homologyMap_τ₂
        (colZeroShortComplexMap Ψ) K.colZeroShortComplex_shortExact
        L.colZeroShortComplex_shortExact (Q + 1)
        (fun _ _ ↦ inferInstance) (hτ₁_mono (Q + 1) le_rfl) inferInstance

/-- **Column-filtered quasi-isomorphism theorem.** Any column-filtered chain map
`Ψ : K.total ⟶ L.total` whose diagonal column maps `K.col p ⟶ L.col p` are quasi-isomorphisms
for all `p` is itself a quasi-isomorphism. -/
theorem quasiIso_of_filteredTotalHom {K L : CochainBicomplex R} (Ψ : FilteredTotalHom K L)
    (hΨ : ∀ p, QuasiIso (Ψ.diag p)) : QuasiIso Ψ.hom := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (quasiIso_filteredTotalHom_aux (m + 1) Ψ hΨ).1 m (Nat.lt_succ_self m)

/-- Inclusion of `shiftUp1 K.rowsSucc.total` into `K.total`. -/
def rowSuccIncl : shiftUp1 K.rowsSucc.total ⟶ K.total :=
  let incl : ∀ n, (shiftUp1 K.rowsSucc.total).X n ⟶ K.total.X n := fun n ↦
    match n with
    | 0 => 0
    | n + 1 => ModuleCat.ofHom
      { toFun := fun x p q h ↦ match q, h with
          | 0, _ => 0
          | q + 1, h => x p q ⟨by have := h.down; omega⟩
        map_add' := fun x y ↦ by
          funext p q h
          cases q with
          | zero => exact (add_zero 0).symm
          | succ q => rfl
        map_smul' := fun r x ↦ by
          funext p q h
          cases q with
          | zero => exact (smul_zero r).symm
          | succ q => rfl }
  CochainComplex.ofHom incl (fun n ↦ match n with
    | 0 => by
      change (0 : (shiftUp1 K.rowsSucc.total).X 0 ⟶ K.total.X 0) ≫ K.total.d 0 1 =
        (shiftUp1 K.rowsSucc.total).d 0 1 ≫ incl 1
      rw [shiftUp1_d_zero, zero_comp, zero_comp]
    | n + 1 => by
      apply ModuleCat.hom_ext
      ext x p q h
      have hdK : K.total.d (n + 1) (n + 2) = K.totalD (n + 1) := K.total_d (n + 1)
      have hcomp : (shiftUp1 K.rowsSucc.total).d (n + 1) (n + 2) =
          K.rowsSucc.totalD n := by
        rw [shiftUp1_d_succ]
        exact K.rowsSucc.total_d n
      change ((K.total.d (n + 1) (n + 2)).hom ((incl (n + 1)).hom x)) p q h =
        (((shiftUp1 K.rowsSucc.total).d (n + 1) (n + 2) ≫ incl (n + 2)).hom x) p q h
      rw [hdK, hcomp]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [totalD_hom_apply, totalD_hom_apply]
      have hd := h.down
      have hincl0 : ∀ (m : ℕ) (z : (shiftUp1 K.rowsSucc.total).X (m + 1)) (p' : ℕ) h',
          ((incl (m + 1)).hom z) p' 0 h' = 0 := fun _ _ _ _ ↦ rfl
      have hinclS : ∀ (m : ℕ) (z : (shiftUp1 K.rowsSucc.total).X (m + 1)) (p' q' : ℕ) h',
          ((incl (m + 1)).hom z) p' (q' + 1) h' = z p' q' ⟨by have := h'.down; omega⟩ :=
        fun _ _ _ _ _ ↦ rfl
      rcases p with _ | p <;> rcases q with _ | _ | q
      · omega
      · omega
      · dsimp only [totalDFun]
        rw [hinclS, hinclS]
        rfl
      · dsimp only [totalDFun]
        rw [hincl0, hincl0, map_zero]
      · dsimp only [totalDFun]
        rw [hinclS, hincl0, hinclS, map_zero, smul_zero, add_zero]
        rfl
      · dsimp only [totalDFun]
        rw [hinclS, hinclS, hinclS]
        rfl)

/-- Projection of `K.total` onto row `0`. -/
def rowZeroProj : K.total ⟶ K.row 0 :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      { toFun := fun x ↦ x n 0 ⟨add_zero n⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      have hd1 : K.total.d n (n + 1) = K.totalD n := K.total_d n
      have hd2 : (K.row 0).d n (n + 1) = K.dh n 0 := K.row_d 0 n
      change ((K.row 0).d n (n + 1)).hom (x n 0 ⟨add_zero n⟩) =
        ((K.total.d n (n + 1)).hom x) (n + 1) 0 ⟨add_zero (n + 1)⟩
      rw [hd1, hd2, totalD_hom_apply]
      rfl)

/-- The composition `K.rowSuccIncl ≫ K.rowZeroProj` vanishes. -/
lemma rowSuccIncl_comp_rowZeroProj : K.rowSuccIncl ≫ K.rowZeroProj = 0 := by
  ext n : 1
  cases n with
  | zero =>
    change (0 : (shiftUp1 K.rowsSucc.total).X 0 ⟶ K.total.X 0) ≫ K.rowZeroProj.f 0 = 0
    rw [zero_comp]
  | succ n =>
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The short exact sequence `0 → shiftUp1 (Tot (rowsSucc K)) → Tot K → row 0 → 0`. -/
abbrev rowZeroShortComplex : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk K.rowSuccIncl K.rowZeroProj K.rowSuccIncl_comp_rowZeroProj

private lemma rowZeroShortComplex_shortExact : K.rowZeroShortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  cases n with
  | zero =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro x
      constructor
      · intro hx
        refine ⟨(PUnit.unit : ModuleCat.of R PUnit), ?_⟩
        funext p q h
        have hd := h.down
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
        exact hx.symm
      · rintro ⟨_, rfl⟩
        rfl
    · rw [ModuleCat.mono_iff_injective]
      intro a b _
      exact @Subsingleton.elim PUnit _ a b
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      refine ⟨fun p q h ↦ match p, q, h with
        | 0, 0, _ => y
        | _ + 1, _, h => (by have := h.down; omega)
        | 0, _ + 1, h => (by have := h.down; omega), rfl⟩
  | succ n =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro x
      constructor
      · intro hx
        refine ⟨fun p q h ↦ x p (q + 1) ⟨by have := h.down; omega⟩, ?_⟩
        funext p q h
        have hd := h.down
        cases q with
        | zero =>
          obtain rfl : p = n + 1 := by omega
          exact hx.symm
        | succ q => rfl
      · rintro ⟨_, rfl⟩
        rfl
    · rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      funext p q h
      exact congrFun (congrFun (congrFun hxy p) (q + 1)) ⟨by have := h.down; omega⟩
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      refine ⟨fun p q h ↦ match p, q, h with
        | p, 0, h =>
            cast (congrArg (fun a ↦ (K.X a 0 : Type u)) (by have := h.down; omega : n + 1 = p)) y
        | _, _ + 1, _ => 0, ?_⟩
      rfl

/-- **Stupid-filtration vanishing for total complexes.** If `H^p(K.row q) = 0` for all
`p + q = n`, then `H^n(K.total) = 0`. -/
theorem subsingleton_homology_total_of_rows :
    ∀ (n : ℕ) (K : CochainBicomplex R),
      (∀ p q, p + q = n → Subsingleton ((K.row q).homology p)) →
      Subsingleton (K.total.homology n) := by
  intro n
  induction n with
  | zero =>
    intro K hK
    have hz1 : IsZero ((shiftUp1 K.rowsSucc.total).homology 0) :=
      isZero_shiftUp1_homology_zero K.rowsSucc.total
    have hz3 : IsZero ((K.row 0).homology 0) :=
      have _ := hK 0 0 rfl
      ModuleCat.isZero_of_subsingleton _
    have hex := K.rowZeroShortComplex_shortExact.homology_exact₂ 0
    exact ModuleCat.subsingleton_of_isZero (hex.isZero_X₂ (hz1.eq_of_src _ _) (hz3.eq_of_tgt _ _))
  | succ n ih =>
    intro K hK
    have hsub1 : Subsingleton (K.rowsSucc.total.homology n) :=
      ih K.rowsSucc fun p q h ↦ hK p (q + 1) (by omega)
    have hz1 : IsZero ((shiftUp1 K.rowsSucc.total).homology (n + 1)) :=
      (ModuleCat.isZero_of_subsingleton _).of_iso (shiftUp1HomologySuccIso K.rowsSucc.total n)
    have hz3 : IsZero ((K.row 0).homology (n + 1)) :=
      have _ := hK (n + 1) 0 (add_zero _)
      ModuleCat.isZero_of_subsingleton _
    have hex := K.rowZeroShortComplex_shortExact.homology_exact₂ (n + 1)
    exact ModuleCat.subsingleton_of_isZero (hex.isZero_X₂ (hz1.eq_of_src _ _) (hz3.eq_of_tgt _ _))

/-- When all vertical differentials of `K` vanish, `rowZeroProj : K.total ⟶ K.row 0` admits a
chain-map section. -/
private def rowZeroSectionOfDvZero (hdv : ∀ p q, K.dv p q = 0) : K.row 0 ⟶ K.total :=
  let sec : ∀ n, (K.row 0).X n ⟶ K.total.X n := fun n ↦ ModuleCat.ofHom
    { toFun := fun y p q h ↦ match q, h with
        | 0, h =>
            cast (congrArg (fun a ↦ (K.X a 0 : Type u)) (by have := h.down; omega : n = p)) y
        | _ + 1, _ => 0
      map_add' := fun x y ↦ by
        funext p q h
        have hd := h.down
        cases q with
        | zero =>
          obtain rfl : p = n := by omega
          rfl
        | succ q => exact (add_zero 0).symm
      map_smul' := fun r x ↦ by
        funext p q h
        have hd := h.down
        cases q with
        | zero =>
          obtain rfl : p = n := by omega
          rfl
        | succ q => exact (smul_zero r).symm }
  CochainComplex.ofHom sec (fun n ↦ by
    apply ModuleCat.hom_ext
    ext y p q h
    have hd1 : K.total.d n (n + 1) = K.totalD n := K.total_d n
    have hd2 : (K.row 0).d n (n + 1) = K.dh n 0 := K.row_d 0 n
    have hsec0 : ∀ (m : ℕ) (z : (K.row 0).X m) h', ((sec m).hom z) m 0 h' = z :=
      fun _ _ _ ↦ rfl
    have hsecS : ∀ (m : ℕ) (z : (K.row 0).X m) (p' q' : ℕ) h',
        ((sec m).hom z) p' (q' + 1) h' = 0 := fun _ _ _ _ _ ↦ rfl
    change ((K.total.d n (n + 1)).hom ((sec n).hom y)) p q h =
      ((sec (n + 1)).hom (((K.row 0).d n (n + 1)).hom y)) p q h
    rw [hd1, hd2, totalD_hom_apply]
    have hd := h.down
    cases q with
    | zero =>
      obtain rfl : p = n + 1 := by omega
      dsimp only [totalDFun]
      rw [hsec0, hsec0]
    | succ q =>
      rw [hsecS]
      cases p with
      | zero =>
        cases q with
        | zero =>
          dsimp only [totalDFun]
          simp [hdv]
        | succ q =>
          dsimp only [totalDFun]
          rw [hsecS, map_zero]
      | succ p =>
        cases q with
        | zero =>
          dsimp only [totalDFun]
          rw [hsecS, map_zero]
          simp [hdv]
        | succ q =>
          dsimp only [totalDFun]
          rw [hsecS, hsecS, map_zero, map_zero, smul_zero, add_zero])

/-- When all vertical differentials of `K` vanish, `rowSuccIncl : shiftUp1 K.rowsSucc.total ⟶`
`K.total` admits a chain-map retraction. -/
private def rowSuccRetractOfDvZero (hdv : ∀ p q, K.dv p q = 0) :
    K.total ⟶ shiftUp1 K.rowsSucc.total :=
  CochainComplex.ofHom
    (fun n ↦ match n with
      | 0 => 0
      | n + 1 => ModuleCat.ofHom
        { toFun := fun x p q h ↦ x p (q + 1) ⟨by have := h.down; omega⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
    (fun n ↦ match n with
      | 0 => by
        apply ModuleCat.hom_ext
        ext x p q h
        obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h.down
        have hd1 : K.total.d 0 1 = K.totalD 0 := K.total_d 0
        have hd2 : (shiftUp1 K.rowsSucc.total).d 0 1 = 0 := shiftUp1_d_zero _
        change (((shiftUp1 K.rowsSucc.total).d 0 1).hom 0) 0 0 h =
          ((K.total.d 0 1).hom x) 0 1 ⟨rfl⟩
        rw [hd1, hd2, totalD_hom_apply]
        dsimp only [totalDFun]
        simp only [hdv, ModuleCat.hom_zero, LinearMap.zero_apply]
        rfl
      | n + 1 => by
        apply ModuleCat.hom_ext
        ext x p q h
        have hd := h.down
        have hd1 : K.total.d (n + 1) (n + 2) = K.totalD (n + 1) := K.total_d (n + 1)
        have hd2 : (shiftUp1 K.rowsSucc.total).d (n + 1) (n + 2) = K.rowsSucc.totalD n := by
          rw [shiftUp1_d_succ]
          exact K.rowsSucc.total_d n
        let y : K.rowsSucc.totalX n := fun p' q' h' ↦
          x p' (q' + 1) ⟨by have := h'.down; omega⟩
        change (((shiftUp1 K.rowsSucc.total).d (n + 1) (n + 2)).hom y) p q h =
          ((K.total.d (n + 1) (n + 2)).hom x) p (q + 1) ⟨by omega⟩
        rw [hd1, hd2, totalD_hom_apply, totalD_hom_apply]
        rcases p with _ | p <;> rcases q with _ | q
        · omega
        · dsimp [y, totalDFun, rowsSucc]
        · dsimp [y, totalDFun, rowsSucc]
          simp [hdv]
        · dsimp [y, totalDFun, rowsSucc])

/-- **Row-splitting when vertical differentials vanish.** If `K.dv = 0` everywhere and
`H^{p + q}(K.total) = 0`, then `H^p(K.row q) = 0`. -/
theorem subsingleton_homology_row_of_subsingleton_homology_total_of_dv_zero :
    ∀ (q p : ℕ) (K : CochainBicomplex R),
      (∀ a b, K.dv a b = 0) →
      Subsingleton (K.total.homology (p + q)) →
      Subsingleton ((K.row q).homology p) := by
  intro q
  induction q with
  | zero =>
    intro p K hdv htot
    have hsec : K.rowZeroSectionOfDvZero hdv ≫ K.rowZeroProj = 𝟙 (K.row 0) := by
      ext n : 1
      apply ModuleCat.hom_ext
      ext x
      rfl
    have hhom : HomologicalComplex.homologyMap (K.rowZeroSectionOfDvZero hdv) p ≫
        HomologicalComplex.homologyMap K.rowZeroProj p = 𝟙 ((K.row 0).homology p) := by
      rw [← HomologicalComplex.homologyMap_comp, hsec, HomologicalComplex.homologyMap_id]
    refine ⟨fun x y ↦ ?_⟩
    have hx := congrArg (fun f ↦ f.hom x) hhom
    have hy := congrArg (fun f ↦ f.hom y) hhom
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at hx hy
    rw [← hx, ← hy]
    congr 1
    exact Subsingleton.elim _ _
  | succ q ih =>
    intro p K hdv htot
    have hret : K.rowSuccIncl ≫ K.rowSuccRetractOfDvZero hdv =
        𝟙 (shiftUp1 K.rowsSucc.total) := by
      ext n : 1
      cases n with
      | zero =>
        apply ModuleCat.hom_ext
        ext x
      | succ n =>
        apply ModuleCat.hom_ext
        ext x p' q' h'
        rfl
    have hhom : HomologicalComplex.homologyMap K.rowSuccIncl (p + q + 1) ≫
        HomologicalComplex.homologyMap (K.rowSuccRetractOfDvZero hdv) (p + q + 1) =
        𝟙 ((shiftUp1 K.rowsSucc.total).homology (p + q + 1)) := by
      rw [← HomologicalComplex.homologyMap_comp, hret, HomologicalComplex.homologyMap_id]
    have hsubShift : Subsingleton ((shiftUp1 K.rowsSucc.total).homology (p + q + 1)) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx := congrArg (fun f ↦ f.hom x) hhom
      have hy := congrArg (fun f ↦ f.hom y) hhom
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at hx hy
      rw [← hx, ← hy]
      congr 1
      exact @Subsingleton.elim _ htot _ _
    have hsubSucc : Subsingleton (K.rowsSucc.total.homology (p + q)) :=
      (shiftUp1HomologySuccIso K.rowsSucc.total (p + q)).toLinearEquiv.toEquiv.subsingleton_congr.mp
        hsubShift
    exact ih p K.rowsSucc (fun a b ↦ hdv a (b + 1)) hsubSucc

/-- The `(p, q)`-object of `K.colsSucc` is `K.X (p + 1) q`. -/
@[simp] lemma colsSucc_X (p q : ℕ) : K.colsSucc.X p q = K.X (p + 1) q := rfl

/-- The horizontal differential of `K.colsSucc` at `(p, q)` is `K.dh (p + 1) q`. -/
@[simp] lemma colsSucc_dh (p q : ℕ) : K.colsSucc.dh p q = K.dh (p + 1) q := rfl

/-- The vertical differential of `K.colsSucc` at `(p, q)` is `-K.dv (p + 1) q`. -/
@[simp] lemma colsSucc_dv (p q : ℕ) : K.colsSucc.dv p q = -K.dv (p + 1) q := rfl

/-- The `(p, q)`-object of `K.rowsSucc` is `K.X p (q + 1)`. -/
@[simp] lemma rowsSucc_X (p q : ℕ) : K.rowsSucc.X p q = K.X p (q + 1) := rfl

/-- The horizontal differential of `K.rowsSucc` at `(p, q)` is `K.dh p (q + 1)`. -/
@[simp] lemma rowsSucc_dh (p q : ℕ) : K.rowsSucc.dh p q = K.dh p (q + 1) := rfl

/-- The vertical differential of `K.rowsSucc` at `(p, q)` is `K.dv p (q + 1)`. -/
@[simp] lemma rowsSucc_dv (p q : ℕ) : K.rowsSucc.dv p q = K.dv p (q + 1) := rfl

section

variable (R)

/-- Concrete first-quadrant cochain bicomplex concentrated in bidegree `(0, 0)` with value `R` and
`PUnit` in all other bidegrees, with zero horizontal and vertical differentials. -/
def singleZeroZero : CochainBicomplex R where
  X
    | 0, 0 => ModuleCat.of R R
    | _, _ => ModuleCat.of R PUnit
  dh _ _ := 0
  dv _ _ := 0
  dh_comp_dh _ _ := zero_comp
  dv_comp_dv _ _ := zero_comp
  dh_comp_dv _ _ := by rw [zero_comp, comp_zero]

/-- The `(0, 0)`-object of `singleZeroZero R` is `R`. -/
@[simp]
lemma singleZeroZero_X_zero_zero :
    (singleZeroZero R).X 0 0 = ModuleCat.of R R := rfl

/-- Every horizontal differential of `singleZeroZero R` vanishes. -/
@[simp]
lemma singleZeroZero_dh (p q : ℕ) :
    (singleZeroZero R).dh p q = 0 := rfl

/-- Every vertical differential of `singleZeroZero R` vanishes. -/
@[simp]
lemma singleZeroZero_dv (p q : ℕ) :
    (singleZeroZero R).dv p q = 0 := rfl

/-- The degree-`0` total module of `singleZeroZero R` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial_totalX_zero_singleZeroZero [Nontrivial R] :
    Nontrivial ((singleZeroZero R).totalX 0) := by
  let x₁ : (singleZeroZero R).totalX 0 := fun p q h ↦
    match p, q, h with
    | 0, 0, _ => (1 : R)
    | _ + 1, _, h => (by have := h.down; omega)
    | 0, _ + 1, h => (by have := h.down; omega)
  refine ⟨⟨0, x₁, fun h ↦ ?_⟩⟩
  have h01 : (0 : R) = (1 : R) := congrFun (congrFun (congrFun h 0) 0) ⟨rfl⟩
  exact zero_ne_one h01

/-- The degree-`0` total homology of `singleZeroZero R` is nontrivial whenever `R` is
nontrivial. -/
theorem nontrivial_homology_zero_singleZeroZero [Nontrivial R] :
    Nontrivial ((singleZeroZero R).total.homology 0) := by
  let K := singleZeroZero R
  let S := K.total.sc 0
  refine S.moduleCatHomologyIso.toLinearEquiv.toEquiv.nontrivial_congr.mpr ?_
  have hf0 : S.f = 0 := K.total.shape _ 0 (by simp [ComplexShape.up])
  have hd0 : K.total.d 0 1 = 0 := by
    rw [K.total_d 0]
    apply ModuleCat.hom_ext
    ext x p q h
    change (K.totalD 0).hom x p q h = 0
    rw [totalD_hom_apply]
    have hd := h.down
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = 0 := by omega
      rfl
    · obtain rfl : p = 0 := by omega
      rfl
    · omega
  have hg0 : S.g = 0 := by
    have hnext : (ComplexShape.up ℕ).next 0 = 1 := sc_next_eq 0
    have hcomp : S.g ≫ (K.total.XIsoOfEq hnext).hom = 0 :=
      (d_comp_XIsoOfEq_hom K.total hnext).trans hd0
    exact (cancel_mono (K.total.XIsoOfEq hnext).hom).mp (hcomp.trans zero_comp.symm)
  let x₁ : K.totalX 0 := fun p q h ↦
    match p, q, h with
    | 0, 0, _ => (1 : R)
    | _ + 1, _, h => (by have := h.down; omega)
    | 0, _ + 1, h => (by have := h.down; omega)
  have hx₁_ker : x₁ ∈ LinearMap.ker S.g.hom := by
    change S.g.hom x₁ = 0
    rw [hg0]
    rfl
  refine ⟨⟨0, Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) ⟨x₁, hx₁_ker⟩,
    fun h ↦ ?_⟩⟩
  have hmem : (⟨x₁, hx₁_ker⟩ : LinearMap.ker S.g.hom) ∈ LinearMap.range S.moduleCatToCycles :=
    (Submodule.Quotient.mk_eq_zero _).mp h.symm
  obtain ⟨w, hw⟩ := hmem
  have hval : S.f.hom w = x₁ := congrArg Subtype.val hw
  rw [hf0, ModuleCat.hom_zero, LinearMap.zero_apply] at hval
  have h01 : (0 : R) = (1 : R) := congrFun (congrFun (congrFun hval 0) 0) ⟨rfl⟩
  exact zero_ne_one h01

end

end CochainBicomplex

end AlgebraicGeometry.Cohomology.BicomplexHomology

end
