module

public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjective
public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Module.GradedModule.Prod
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Explicit Minimal Sullivan Models and Formality of Spheres and Complex Projective Spaces

This module proves the explicit minimal Sullivan models, generator rank formulas, cohomology
quasi-isomorphisms, and strict formality of odd-dimensional spheres $S^{2k+1}$, even-dimensional
spheres $S^{2k}$, and complex projective spaces $\mathbb{C}P^n$ over fields of characteristic zero,
following Sullivan (1977) and Félix–Halperin–Thomas (*Rational Homotopy Theory*, GTM 205, 2001,
Examples 12.1–12.2).

## Main declarations

* `RationalHomotopy.oddSphereMinimalAlgebra`, `RationalHomotopy.oddSphereCohomologyCdga`,
  `RationalHomotopy.minimalModel_oddSphere`: minimal Sullivan model $(\Lambda(x_{2k+1}), d = 0)$,
  generator rank formula, and formality of $S^{2k+1}$.
* `RationalHomotopy.truncatedEvenPolyCdga`, `RationalHomotopy.evenSphereMinimalAlgebra`,
  `RationalHomotopy.evenSphereCohomologyCdga`, `RationalHomotopy.minimalModel_evenSphere`:
  minimal Sullivan model $(\Lambda(x_{2k}, y_{4k-1}),\, dx = 0,\, dy = x^2)$, generator rank
  formula, and formality of $S^{2k}$.
* `RationalHomotopy.complexProjMinimalAlgebra`, `RationalHomotopy.complexProjCohomologyCdga`,
  `RationalHomotopy.minimalModel_complexProjective`: minimal Sullivan model
  $(\Lambda(x_2, y_{2n+1}),\, dx = 0,\, dy = x^{n+1})$, generator rank formula, and formality of
  $\mathbb{C}P^n$.
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

private def submoduleProdLinearEquiv {R M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    (p : Submodule R M₁) (q : Submodule R M₂) : ↥(p.prod q) ≃ₗ[R] ↥p × ↥q where
  toFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

section ClassicalModels

private theorem finrank_finsuppUnit_piece {K : Type u} [Field K] (d p : ℤ) :
    Module.finrank K ((TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ d)).piece p) =
      if p = d then 1 else 0 := by
  split_ifs with hpd
  · subst hpd
    have htop : (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ p)).piece p = ⊤ := by
      rw [eq_top_iff]; intro c _
      exact TauCeti.InternalGrading.mem_finsupp_piece_iff.mpr fun _ _ ↦ rfl
    rw [htop, finrank_top]
    exact (Finsupp.uniqueLinearEquiv K K ()).finrank_eq.trans (Module.finrank_self K)
  · have hbot : (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ d)).piece p = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      rw [Finsupp.unique_single c]
      by_cases hc0 : c () = 0
      · simp [hc0]
      · exact absurd ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc0).symm hpd
    rw [hbot, finrank_bot]

private theorem liftDerivation_zero_apply {K : Type u} [CommRing K] {V : Type u}
    [AddCommGroup V] [Module K V] (G : TauCeti.InternalGrading K V ℤ)
    (a : TauCeti.SignedSym G) :
    TauCeti.SignedSym.liftDerivation (0 : V →ₗ[K] TauCeti.SignedSym G)
      (TauCeti.LinearMap.isHomogeneous_zero G.piece (TauCeti.signedSymPiece G) 1)
      (uzpow_one (-1)) a = 0 := by
  induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece G) with
  | zero => simp
  | @homogeneous _ b =>
    refine (TauCeti.SignedSym.homogeneous_induction G
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece G q ∧
        TauCeti.SignedSym.liftDerivation (0 : V →ₗ[K] TauCeti.SignedSym G)
          (TauCeti.LinearMap.isHomogeneous_zero G.piece (TauCeti.signedSymPiece G) 1)
          (uzpow_one (-1)) c = 0)
      ⟨SetLike.GradedOne.one_mem, TauCeti.SignedSym.liftDerivation_one _ _⟩
      (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece G hx, by
        rw [TauCeti.SignedSym.liftDerivation_generator, LinearMap.zero_apply]⟩)
      (fun _ _ u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
        rw [TauCeti.SignedSym.liftDerivation_mul _ _ hu.1, hu.2, hv.2, zero_mul, mul_zero,
          smul_zero, add_zero]⟩)
      (fun _ ↦ ⟨zero_mem _, map_zero _⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by rw [map_add, hu.2, hv.2, add_zero]⟩)
      (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by rw [map_smul, hu.2, smul_zero]⟩)
      b.2).2
  | add _ _ hx hy => rw [map_add, hx, hy, add_zero]

/-- The canonical minimal Sullivan algebra $(\Lambda(x_{2k+1}), d = 0)$ of an odd-dimensional
sphere $S^{2k+1}$, wrapping `TauCeti.SignedSym.oddSphereGrading`. -/
def oddSphereMinimalAlgebra (K : Type u) [CommRing K] (k : ℕ) : MinimalSullivanAlgebra K where
  Gen := Unit →₀ K
  grading := TauCeti.SignedSym.oddSphereGrading K k
  piece_nonpos _ hp := TauCeti.SignedSym.oddSphereGrading_piece_eq_bot_of_nonpos k hp
  δ := 0
  isHomogeneous_δ := TauCeti.LinearMap.isHomogeneous_zero _ _ 1
  isDG := (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff
    (TauCeti.LinearMap.isHomogeneous_zero _ _ 1)).mpr fun _ ↦ by simp
  isMinimal := TauCeti.SignedSym.isMinimalDifferential_oddSphere k
  isNilpotent := isSullivanNilpotent_zero _

@[simp]
theorem oddSphereMinimalAlgebra_δ (K : Type u) [CommRing K] (k : ℕ) :
    (oddSphereMinimalAlgebra K k).δ = 0 :=
  rfl

/-- The exterior cohomology CDGA $\Lambda(u_{2k+1})$ ($d = 0$) of an odd-dimensional sphere
$S^{2k+1}$. -/
abbrev oddSphereCohomologyCdga (K : Type u) [CommRing K] (k : ℕ) : CochainCDGA K :=
  (oddSphereMinimalAlgebra K k).toCDGA

/-- **Minimal Sullivan Model of Odd Spheres** (Félix–Halperin–Thomas, *Rational Homotopy Theory*,
GTM 205, Example 12.1): for $k \ge 1$, the exterior CDGA $H^*(S^{2k+1}; K) = \Lambda(u_{2k+1})$ has
minimal Sullivan model `oddSphereMinimalAlgebra K k` with a single generator in degree $2k + 1$ and
zero differential, and is strictly formal. -/
theorem minimalModel_oddSphere {K : Type u} [Field K] {k : ℕ} (_hk : 1 ≤ k) :
    Nonempty (QuasiIso (oddSphereMinimalAlgebra K k).toCDGA (oddSphereCohomologyCdga K k)) ∧
      IsFormalCdga (oddSphereCohomologyCdga K k) ∧
      (∀ p : ℤ, Module.finrank K ((oddSphereMinimalAlgebra K k).grading.piece p) =
        if p = 2 * (k : ℤ) + 1 then 1 else 0) := by
  have hd0 : (oddSphereCohomologyCdga K k).d = 0 :=
    LinearMap.ext fun x ↦ liftDerivation_zero_apply _ x
  refine ⟨⟨QuasiIso.refl _⟩,
    ⟨oddSphereMinimalAlgebra K k, ⟨QuasiIso.refl _⟩,
      ⟨quasiIsoCohomologyCdgaOfZeroDiff (oddSphereCohomologyCdga K k) hd0⟩⟩,
    fun p ↦ finrank_finsuppUnit_piece (2 * (k : ℤ) + 1) p⟩

section EvenTruncatedPoly

/-- Single-generator internal grading placing `Unit →₀ K` in degree `d`. -/
abbrev evenUnitGrading (K : Type u) [CommRing K] (d : ℤ) :
    TauCeti.InternalGrading K (Unit →₀ K) ℤ :=
  TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ d)

/-- Canonical generator of `SignedSym (evenUnitGrading K d)`. -/
abbrev evenUnitGen (K : Type u) [CommRing K] (d : ℤ) :
    TauCeti.SignedSym (evenUnitGrading K d) :=
  TauCeti.SignedSym.generator (evenUnitGrading K d) (Finsupp.single () 1)

private theorem evenUnitGen_pow_mem {K : Type u} [CommRing K] (d : ℤ) (m : ℕ) :
    evenUnitGen K d ^ m ∈ TauCeti.signedSymPiece (evenUnitGrading K d) (d * (m : ℤ)) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact SetLike.GradedOne.one_mem
  | succ m ih =>
    rw [pow_succ]
    have hgen : evenUnitGen K d ∈ TauCeti.signedSymPiece (evenUnitGrading K d) d :=
      TauCeti.generator_mem_signedSymPiece _ (TauCeti.InternalGrading.single_mem_finsupp_piece () 1)
    have hdeg : d * (m : ℤ) + d = d * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    exact hdeg ▸ SetLike.mul_mem_graded ih hgen

private theorem signedSymPiece_evenUnit_odd {K : Type u} [CommRing K] {d : ℤ} (hd : Even d)
    (_hd_pos : 2 ≤ d) {p : ℤ} (hp : Odd p) :
    TauCeti.signedSymPiece (evenUnitGrading K d) p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro a ha
  refine (TauCeti.SignedSym.homogeneous_induction (evenUnitGrading K d)
    (P := fun q b ↦ b ∈ TauCeti.signedSymPiece (evenUnitGrading K d) q ∧ (Odd q → b = 0))
    ⟨SetLike.GradedOne.one_mem, fun h0 ↦ absurd h0 (by decide)⟩
    (fun q c hc ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hc, fun hq ↦ by
      have hc0 : c = 0 := by
        rw [Finsupp.unique_single c]
        by_cases hc' : c () = 0
        · simp [hc']
        · have hdeg := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc'
          subst hdeg; obtain ⟨k₁, hk₁⟩ := hd; obtain ⟨k₂, hk₂⟩ := hq; omega
      rw [hc0, map_zero]⟩)
    (fun q s u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, fun hqs ↦ by
      rcases Int.even_or_odd q with hqe | hqo
      · have hso : Odd s := by
          obtain ⟨k₁, rfl⟩ := hqe; obtain ⟨k₂, hk₂⟩ := hqs
          exact ⟨k₂ - k₁, by omega⟩
        rw [hv.2 hso, mul_zero]
      · rw [hu.2 hqo, zero_mul]⟩)
    (fun _ ↦ ⟨zero_mem _, fun _ ↦ rfl⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, fun hq ↦ by rw [hu.2 hq, hv.2 hq, add_zero]⟩)
    (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, fun hq ↦ by rw [hu.2 hq, smul_zero]⟩)
    ha).2 hp

private theorem evenUnit_mul_comm {K : Type u} [CommRing K] {d : ℤ} (hd : Even d)
    (hd_pos : 2 ≤ d) (a b : TauCeti.SignedSym (evenUnitGrading K d)) :
    a * b = b * a := by
  induction a using DirectSum.Decomposition.inductionOn
      (TauCeti.signedSymPiece (evenUnitGrading K d)) with
  | zero => simp
  | @homogeneous p u =>
    rcases Int.even_or_odd p with hpe | hpo
    · induction b using DirectSum.Decomposition.inductionOn
          (TauCeti.signedSymPiece (evenUnitGrading K d)) with
      | zero => simp
      | @homogeneous q v =>
        have hcomm := TauCeti.SignedSym.mul_eq_uzpow_smul_mul (evenUnitGrading K d) u.2 v.2
        obtain ⟨m, rfl⟩ := hpe
        have hpow : (-1 : ℤˣ) ^ ((m + m) * q) = 1 :=
          (Int.negOnePow_def _).symm.trans (Int.negOnePow_even _ ⟨m * q, by ring⟩)
        simpa [hpow] using hcomm
      | add _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    · rw [eq_zero_of_mem_bot (signedSymPiece_evenUnit_odd hd hd_pos hpo) u.2, zero_mul, mul_zero]
  | add _ _ hx hy => rw [add_mul, mul_add, hx, hy]

/-- Principal homogeneous ideal `(u_d^{r+1})` in `SignedSym (evenUnitGrading K d)`. -/
abbrev evenTruncIdeal (K : Type u) [CommRing K] (d : ℤ) (r : ℕ) :
    Ideal (TauCeti.SignedSym (evenUnitGrading K d)) :=
  Ideal.span {evenUnitGen K d ^ (r + 1)}

/-- When `d ≥ 2` is even, `evenTruncIdeal K d r` is a two-sided ideal. -/
theorem evenTruncIdeal_isTwoSided (K : Type u) [CommRing K] {d : ℤ} (hd : Even d)
    (hd_pos : 2 ≤ d) (r : ℕ) : (evenTruncIdeal K d r).IsTwoSided :=
  ⟨fun b ha ↦ by rw [evenUnit_mul_comm hd hd_pos _ b]; exact Ideal.mul_mem_left _ b ha⟩

/-- Canonical two-sided ideal instance on `evenTruncIdeal K (2 * d) r` for `1 ≤ d`. -/
instance instIsTwoSidedEvenTruncIdeal (K : Type u) [CommRing K] (d r : ℕ) [Fact (1 ≤ d)] :
    (evenTruncIdeal K (2 * (d : ℤ)) r).IsTwoSided :=
  evenTruncIdeal_isTwoSided K ⟨d, by ring⟩ (by have := (Fact.out : 1 ≤ d); omega) r

/-- `evenTruncIdeal K d r` is homogeneous with respect to `signedSymPiece`. -/
theorem evenTruncIdeal_isHomogeneous (K : Type u) [CommRing K] (d : ℤ) (r : ℕ) :
    (evenTruncIdeal K d r).IsHomogeneous (TauCeti.signedSymPiece (evenUnitGrading K d)) :=
  Ideal.isHomogeneous_span_singleton (TauCeti.signedSymPiece (evenUnitGrading K d))
    ⟨d * ((r + 1 : ℕ) : ℤ), evenUnitGen_pow_mem d (r + 1)⟩

instance instGradedAlgebraEvenQuotient (K : Type u) [CommRing K] (d r : ℕ) [Fact (1 ≤ d)] :
    GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece
        (TauCeti.signedSymPiece (evenUnitGrading K (2 * (d : ℤ))))
        (evenTruncIdeal K (2 * (d : ℤ)) r)) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (TauCeti.signedSymPiece (evenUnitGrading K (2 * (d : ℤ))))
    (evenTruncIdeal K (2 * (d : ℤ)) r)
    (evenTruncIdeal_isHomogeneous K (2 * (d : ℤ)) r)

/-- Auxiliary `Fact (1 ≤ d)`-indexed truncated even polynomial CDGA $K[u_{2d}]/(u_{2d}^{r+1})$ with
zero differential. -/
def truncatedEvenPolyCdgaAux (K : Type u) [CommRing K] (d : ℕ) (r : ℕ)
    [Fact (1 ≤ d)] : CochainCDGA K :=
  { Carrier := TauCeti.SignedSym (evenUnitGrading K (2 * (d : ℤ))) ⧸
      evenTruncIdeal K (2 * (d : ℤ)) r
    piece := TauCeti.GradedAlgebra.quotientPiece
      (TauCeti.signedSymPiece (evenUnitGrading K (2 * (d : ℤ))))
      (evenTruncIdeal K (2 * (d : ℤ)) r)
    d := 0
    isCommDG :=
      ⟨TauCeti.isDGAlgebra_zero _, ⟨fun {_ _ _ _} ha hb ↦ by
        obtain ⟨u, hu, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
        obtain ⟨v, hv, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
        rw [Units.smul_def, Int.negOnePow_def, ← map_mul,
          TauCeti.SignedSym.mul_eq_uzpow_smul_mul _ hu hv, Units.smul_def, map_zsmul, map_mul]⟩⟩
    piece_neg := fun p hp ↦ by
      have hd : 1 ≤ d := Fact.out
      have hpos' : ∀ q ≤ 0, (evenUnitGrading K (2 * (d : ℤ))).piece q = ⊥ := fun q hq ↦ by
        rw [Submodule.eq_bot_iff]; intro c hc
        rw [Finsupp.unique_single c]
        by_cases hc0 : c () = 0
        · simp [hc0]
        · have hdeg := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc0
          omega
      rw [TauCeti.GradedAlgebra.quotientPiece_def,
        TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hp, Submodule.map_bot] }

/-- The truncated even polynomial CDGA $K[u_{2d}]/(u_{2d}^{r+1})$ with $|u_{2d}| = 2d \ge 2$ and
zero differential, modeling $H^*(S^{2k}; K)$ ($d = k, r = 1$) and $H^*(\mathbb{C}P^n; K)$
($d = 1, r = n$). -/
abbrev truncatedEvenPolyCdga (K : Type u) [CommRing K] (d : ℕ) (r : ℕ) (hd : 1 ≤ d) :
    CochainCDGA K :=
  @truncatedEvenPolyCdgaAux K _ d r ⟨hd⟩

@[simp]
theorem truncatedEvenPolyCdga_d (K : Type u) [CommRing K] (d : ℕ) (r : ℕ) (hd : 1 ≤ d) :
    (truncatedEvenPolyCdga K d r hd).d = 0 :=
  rfl

private theorem evenUnit_toPoly_injective {K : Type u} [CommRing K] {d : ℤ} (hd : Even d)
    (_hd_pos : 2 ≤ d) :
    ∃ φ : TauCeti.SignedSym (evenUnitGrading K d) →ₐ[K] Polynomial K,
      φ (evenUnitGen K d) = Polynomial.X ∧ Function.Injective φ := by
  let E := evenUnitGrading K d
  let f : (Unit →₀ K) →ₗ[K] Polynomial K :=
    Finsupp.linearCombination K (fun _ : Unit ↦ Polynomial.X)
  have hf_comm : ∀ (p q : ℤ) (x y : Unit →₀ K), x ∈ E.piece p → y ∈ E.piece q →
      f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x) := by
    intro p q x y hx _
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hp : d = p :=
        (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hx) ()
          (fun h ↦ hx0 (by rw [Finsupp.unique_single x, h]; simp))
      subst hp; obtain ⟨m, rfl⟩ := hd
      have hpow : (-1 : ℤˣ) ^ ((m + m) * q) = 1 :=
        (Int.negOnePow_def _).symm.trans (Int.negOnePow_even _ ⟨m * q, by ring⟩)
      rw [hpow, one_smul, mul_comm]
  let φ := TauCeti.SignedSym.lift E f hf_comm
  have hφ_gen : φ (evenUnitGen K d) = Polynomial.X := by
    change TauCeti.SignedSym.lift E f hf_comm
      (TauCeti.SignedSym.generator E (Finsupp.single () 1)) = _
    rw [TauCeti.SignedSym.lift_generator]; simp [f]
  let ev : Polynomial K →ₐ[K] TauCeti.SignedSym E := Polynomial.aeval (evenUnitGen K d)
  have hleft : Function.LeftInverse ev φ := fun a ↦ by
    refine TauCeti.SignedSym.induction E (fun c ↦ ?_) (fun v ↦ ?_)
      (fun _ _ hu hv ↦ by rw [map_mul, map_mul, hu, hv])
      (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv]) a
    · rw [AlgHom.commutes, AlgHom.commutes]
    · rw [Finsupp.unique_single v]
      have hv_eq : Finsupp.single () (v ()) = v () • Finsupp.single () (1 : K) := by simp
      rw [hv_eq, map_smul, map_smul, hφ_gen, map_smul]
      simp only [ev, Polynomial.aeval_X]; rfl
  exact ⟨φ, hφ_gen, hleft.injective⟩

private abbrev twoStageEvenMinimalAlgebra (K : Type u) [CommRing K] (d r : ℕ) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (d_odd : ℤ) (hdeg : (2 * (d : ℤ)) * ((r + 1 : ℕ) : ℤ) = d_odd + 1)
    (hg : TauCeti.LinearMap.IsHomogeneous
      (Finsupp.linearCombination K (fun _ : Unit ↦ evenUnitGen K (2 * (d : ℤ)) ^ (r + 1)))
      (evenUnitGrading K d_odd).piece
      (TauCeti.signedSymPiece (evenUnitGrading K (2 * (d : ℤ)))) 1) :
    MinimalSullivanAlgebra K :=
  let E := evenUnitGrading K (2 * (d : ℤ))
  let O := evenUnitGrading K d_odd
  let g : (Unit →₀ K) →ₗ[K] TauCeti.SignedSym E :=
    Finsupp.linearCombination K (fun _ : Unit ↦ evenUnitGen K (2 * (d : ℤ)) ^ (r + 1))
  { Gen := (Unit →₀ K) × (Unit →₀ K)
    grading := E.prod O
    piece_nonpos := fun p hp ↦ by
      rw [TauCeti.InternalGrading.prod_piece]
      have h1 : E.piece p = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro c hc
        rw [Finsupp.unique_single c]
        by_cases hc0 : c () = 0
        · simp [hc0]
        · have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc0; omega
      have h2 : O.piece p = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro c hc
        rw [Finsupp.unique_single c]
        by_cases hc0 : c () = 0
        · simp [hc0]
        · have := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) () hc0
          have hpos_prod : 2 ≤ (2 * (d : ℤ)) * ((r + 1 : ℕ) : ℤ) := by
            have : 1 ≤ ((r + 1 : ℕ) : ℤ) := by omega
            nlinarith
          omega
      rw [h1, h2, Submodule.prod_bot]
    δ := TauCeti.SignedSym.twoStageDifferential E O g
    isHomogeneous_δ := TauCeti.SignedSym.isHomogeneous_twoStageDifferential hg
    isDG := TauCeti.SignedSym.isDGAlgebra_twoStageDifferential hg
    isMinimal := by
      rw [TauCeti.SignedSym.isMinimalDifferential_twoStageDifferential_iff]
      intro y
      rw [← TauCeti.SignedSym.mem_decomposableSubmodule_iff_decompose, Finsupp.unique_single y]
      simp only [g, Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ _
        (TauCeti.SignedSym.pow_mem_decomposableSubmodule_of_augmentation_eq_zero _
          (TauCeti.SignedSym.augmentation_generator _ _) (by omega))
    isNilpotent := isSullivanNilpotent_twoStageDifferential E O g }

private theorem twoStageEvenTruncated_quasiIso {K : Type u} [Field K] [CharZero K]
    (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (d_odd : ℤ)
    (hdeg : (2 * (d : ℤ)) * ((r + 1 : ℕ) : ℤ) = d_odd + 1)
    (hg : TauCeti.LinearMap.IsHomogeneous
      (Finsupp.linearCombination K (fun _ : Unit ↦ evenUnitGen K (2 * (d : ℤ)) ^ (r + 1)))
      (evenUnitGrading K d_odd).piece
      (TauCeti.signedSymPiece (evenUnitGrading K (2 * (d : ℤ)))) 1) :
    Nonempty (QuasiIso (twoStageEvenMinimalAlgebra K d r hd hr d_odd hdeg hg).toCDGA
      (truncatedEvenPolyCdga K d r hd)) := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : Fact (1 ≤ d) := ⟨hd⟩
  let E := evenUnitGrading K (2 * (d : ℤ))
  let O := evenUnitGrading K d_odd
  let g : (Unit →₀ K) →ₗ[K] TauCeti.SignedSym E :=
    Finsupp.linearCombination K (fun _ : Unit ↦ evenUnitGen K (2 * (d : ℤ)) ^ (r + 1))
  let M := twoStageEvenMinimalAlgebra K d r hd hr d_odd hdeg hg
  have hd_even : Even (2 * (d : ℤ)) := ⟨d, by ring⟩
  have hd_pos : 2 ≤ 2 * (d : ℤ) := by omega
  have hd_odd_odd : Odd d_odd := by
    obtain ⟨m, hm⟩ : Even ((2 * (d : ℤ)) * ((r + 1 : ℕ) : ℤ)) :=
      ⟨(d : ℤ) * ((r + 1 : ℕ) : ℤ), by ring⟩
    exact ⟨m - 1, by omega⟩
  let x := evenUnitGen K (2 * (d : ℤ))
  let y : TauCeti.SignedSym (E.prod O) :=
    TauCeti.SignedSym.generator (E.prod O) (0, Finsupp.single () 1)
  have hy_mem : y ∈ TauCeti.signedSymPiece (E.prod O) d_odd := by
    refine TauCeti.generator_mem_signedSymPiece _ ?_
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨zero_mem _, TauCeti.InternalGrading.single_mem_finsupp_piece () 1⟩
  have hy_sq : y * y = 0 := by
    rw [← pow_two]
    exact TauCeti.sq_eq_zero_of_odd_of_invertible_two hd_odd_odd hy_mem
  let inlMap := TauCeti.SignedSym.inl E O
  let fstMap : TauCeti.signedSymPiece (E.prod O) →ₐᵍ[K] TauCeti.signedSymPiece E :=
    TauCeti.SignedSym.gradedMap (E.prod O) E (LinearMap.fst K _ _)
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦ by
        rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz; simpa using hz.1)
  have hfst_inl : ∀ a : TauCeti.SignedSym E, fstMap (inlMap a) = a := fun a ↦ by
    have hc : fstMap.toAlgHom.comp inlMap.toAlgHom = AlgHom.id K _ :=
      TauCeti.SignedSym.hom_ext E fun v ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        change fstMap (TauCeti.SignedSym.inl E O (TauCeti.SignedSym.generator E v)) = _
        rw [TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.gradedMap_apply,
          TauCeti.SignedSym.map_generator]
        simp
    exact AlgHom.congr_fun hc a
  have hfst_y : fstMap y = 0 := by
    change TauCeti.SignedSym.gradedMap _ _ _ _ (TauCeti.SignedSym.generator _ _) = 0
    rw [TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator]
    simp
  have hinl_comm_y : ∀ a : TauCeti.SignedSym E, inlMap a * y = y * inlMap a := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece E) with
    | zero => simp
    | @homogeneous p u =>
      rcases Int.even_or_odd p with ⟨m, rfl⟩ | hpo
      · have hcomm :=
          TauCeti.SignedSym.mul_eq_uzpow_smul_mul (E.prod O) (inlMap.map_mem u.2) hy_mem
        have hpow : (-1 : ℤˣ) ^ ((m + m) * d_odd) = 1 :=
          (Int.negOnePow_def _).symm.trans (Int.negOnePow_even _ ⟨m * d_odd, by ring⟩)
        simpa [hpow] using hcomm
      · rw [eq_zero_of_mem_bot (signedSymPiece_evenUnit_odd hd_even hd_pos hpo) u.2,
          map_zero, zero_mul, mul_zero]
    | add _ _ hx' hy' => rw [map_add, add_mul, mul_add, hx', hy']
  have hd_inl : ∀ a : TauCeti.SignedSym E, M.toCDGA.d (inlMap a) = 0 := fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece E) with
    | zero => rw [map_zero, map_zero]
    | @homogeneous _ b =>
      refine (TauCeti.SignedSym.homogeneous_induction E
        (P := fun q c ↦ c ∈ TauCeti.signedSymPiece E q ∧ M.toCDGA.d (inlMap c) = 0)
        ⟨SetLike.GradedOne.one_mem, by
          rw [map_one]; exact TauCeti.SignedSym.liftDerivation_one _ _⟩
        (fun _ v hv ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hv, by
          change TauCeti.SignedSym.liftDerivation M.δ M.isHomogeneous_δ (uzpow_one (-1))
            (TauCeti.SignedSym.inl E O (TauCeti.SignedSym.generator E v)) = 0
          rw [TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.liftDerivation_generator]
          simp [M, twoStageEvenMinimalAlgebra, TauCeti.SignedSym.twoStageDifferential_apply]⟩)
        (fun q _ u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
          have hmem : inlMap u ∈ M.toCDGA.piece q := inlMap.map_mem hu.1
          rw [map_mul, M.toCDGA.isDG.leibniz hmem, hu.2, hv.2,
            zero_mul, mul_zero, smul_zero, add_zero]⟩)
        (fun _ ↦ ⟨zero_mem _, by rw [map_zero, map_zero]⟩)
        (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by rw [map_add, map_add, hu.2, hv.2, add_zero]⟩)
        (fun _ r' _ hu ↦ ⟨Submodule.smul_mem _ r' hu.1, by
          rw [map_smul, map_smul, hu.2, smul_zero]⟩)
        b.2).2
    | add _ _ hx' hy' => rw [map_add, map_add, hx', hy', add_zero]
  have hd_y : M.toCDGA.d y = inlMap (x ^ (r + 1)) := by
    change TauCeti.SignedSym.liftDerivation M.δ M.isHomogeneous_δ (uzpow_one (-1)) y = _
    rw [TauCeti.SignedSym.liftDerivation_generator]
    simp [M, twoStageEvenMinimalAlgebra, E, O, x, inlMap, evenUnitGen]
  have hd_inl_mul_y : ∀ b : TauCeti.SignedSym E,
      M.toCDGA.d (inlMap b * y) = inlMap (b * x ^ (r + 1)) := fun b ↦ by
    induction b using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece E) with
    | zero => rw [map_zero, zero_mul, zero_mul, map_zero, map_zero]
    | @homogeneous p u =>
      rcases Int.even_or_odd p with ⟨m, rfl⟩ | hpo
      · have hmem : inlMap u.1 ∈ M.toCDGA.piece (m + m) := inlMap.map_mem u.2
        rw [M.toCDGA.isDG.leibniz hmem, hd_inl, zero_mul, zero_add, hd_y,
          Units.smul_def, Int.negOnePow_even _ ⟨m, by ring⟩, Units.val_one, one_zsmul, ← map_mul]
      · rw [eq_zero_of_mem_bot (signedSymPiece_evenUnit_odd hd_even hd_pos hpo) u.2,
          map_zero, zero_mul, zero_mul, map_zero, map_zero]
    | add _ _ hx' hy' => rw [map_add, add_mul, map_add, hx', hy', add_mul, map_add]
  have hspan : ∀ {p : ℤ} {z : TauCeti.SignedSym (E.prod O)},
      z ∈ TauCeti.signedSymPiece (E.prod O) p →
      ∃ b ∈ TauCeti.signedSymPiece E (p - d_odd), z = inlMap (fstMap z) + inlMap b * y := by
    intro p z hz
    suffices ∃ a ∈ TauCeti.signedSymPiece E p, ∃ b ∈ TauCeti.signedSymPiece E (p - d_odd),
        z = inlMap a + inlMap b * y by
      obtain ⟨a, _, b, hb, hzab⟩ := this
      have ha_eq : fstMap z = a := by
        rw [hzab, map_add, map_mul, hfst_inl, hfst_y, mul_zero, add_zero]
      exact ⟨b, hb, ha_eq ▸ hzab⟩
    refine (TauCeti.SignedSym.homogeneous_induction (E.prod O)
      (P := fun q w ↦ w ∈ TauCeti.signedSymPiece (E.prod O) q ∧
        ∃ a ∈ TauCeti.signedSymPiece E q, ∃ b ∈ TauCeti.signedSymPiece E (q - d_odd),
          w = inlMap a + inlMap b * y)
      ⟨SetLike.GradedOne.one_mem, ⟨1, SetLike.GradedOne.one_mem, 0, zero_mem _, by simp⟩⟩
      (fun q ⟨v₁, v₂⟩ hv ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hv, ?_⟩)
      (fun q s u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, ?_⟩)
      (fun _ ↦ ⟨zero_mem _, ⟨0, zero_mem _, 0, zero_mem _, by simp⟩⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, ?_⟩)
      (fun _ c _ hu ↦ ⟨Submodule.smul_mem _ c hu.1, ?_⟩)
      hz).2
    · rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hv
      have hv_split : TauCeti.SignedSym.generator (E.prod O) (v₁, v₂) =
          inlMap (TauCeti.SignedSym.generator E v₁) + v₂ () • y := by
        conv_lhs => rw [Finsupp.unique_single v₂]
        have hv₂_eq : (v₁, Finsupp.single () (v₂ ())) =
            (v₁, 0) + v₂ () • ((0 : Unit →₀ K), Finsupp.single () (1 : K)) := by ext <;> simp
        rw [hv₂_eq, map_add, map_smul, ← TauCeti.SignedSym.inl_generator]
      by_cases hv₂0 : v₂ () = 0
      · refine ⟨TauCeti.SignedSym.generator E v₁, TauCeti.generator_mem_signedSymPiece E hv.1,
          0, zero_mem _, ?_⟩
        rw [hv_split, hv₂0, zero_smul, map_zero, zero_mul]
      · have hq : d_odd = q := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hv.2) () hv₂0
        subst hq; rw [sub_self]
        refine ⟨TauCeti.SignedSym.generator E v₁, TauCeti.generator_mem_signedSymPiece E hv.1,
          algebraMap K (TauCeti.SignedSym E) (v₂ ()),
          SetLike.algebraMap_mem_graded (TauCeti.signedSymPiece E) (v₂ ()), ?_⟩
        have h1 : inlMap (algebraMap K (TauCeti.SignedSym E) (v₂ ())) * y = v₂ () • y := by
          have hc : inlMap (algebraMap K (TauCeti.SignedSym E) (v₂ ())) =
              algebraMap K (TauCeti.SignedSym (E.prod O)) (v₂ ()) :=
            inlMap.toAlgHom.commutes (v₂ ())
          rw [hc, ← Algebra.smul_def]
        rw [hv_split, h1]
    · obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hu.2
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hv.2
      have hdeg1 : q + (s - d_odd) = q + s - d_odd := by ring
      have hdeg2 : q - d_odd + s = q + s - d_odd := by ring
      refine ⟨a₁ * a₂, SetLike.mul_mem_graded ha₁ ha₂,
        a₁ * b₂ + b₁ * a₂,
        add_mem (hdeg1 ▸ SetLike.mul_mem_graded ha₁ hb₂) (hdeg2 ▸ SetLike.mul_mem_graded hb₁ ha₂),
        ?_⟩
      have hy_a₂ : (inlMap b₁ * y) * inlMap a₂ = inlMap (b₁ * a₂) * y := by
        rw [mul_assoc, ← hinl_comm_y a₂, ← mul_assoc, ← map_mul]
      have hy_y : (inlMap b₁ * y) * (inlMap b₂ * y) = 0 := by
        rw [mul_assoc, ← mul_assoc y, ← hinl_comm_y b₂, mul_assoc (inlMap b₂), hy_sq,
          mul_zero, mul_zero]
      rw [add_mul, mul_add, mul_add, ← map_mul, ← mul_assoc (inlMap a₁), ← map_mul,
        hy_a₂, hy_y, add_zero, map_add, add_mul, add_assoc]
    · obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hu.2
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hv.2
      exact ⟨a₁ + a₂, add_mem ha₁ ha₂, b₁ + b₂, add_mem hb₁ hb₂, by
        rw [map_add, map_add, add_mul]; abel⟩
    · obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hu.2
      exact ⟨c • a₁, Submodule.smul_mem _ c ha₁, c • b₁, Submodule.smul_mem _ c hb₁, by
        rw [smul_add, map_smul, map_smul, smul_mul_assoc]⟩
  let I := evenTruncIdeal K (2 * (d : ℤ)) r
  let T := truncatedEvenPolyCdga K d r hd
  let qGraded : TauCeti.signedSymPiece E →ₐᵍ[K] T.piece :=
    { toAlgHom := Ideal.Quotient.mkₐ K I
      map_mem := fun {i a} ha ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I ha }
  let πGraded : M.toCDGA.piece →ₐᵍ[K] T.piece := qGraded.comp fstMap
  let π : M.toCDGA.Hom T :=
    { toGradedAlgHom := πGraded
      map_d' := d_comp_gradedAlgHom M.isHomogeneous_δ T πGraded fun ⟨v₁, v₂⟩ ↦ by
        have hmem : x ^ (r + 1) ∈ I := Ideal.mem_span_singleton_self _
        have hmk0 : Ideal.Quotient.mk I
            (fstMap (TauCeti.SignedSym.twoStageDifferential E O g (v₁, v₂))) = 0 := by
          rw [TauCeti.SignedSym.twoStageDifferential_apply, hfst_inl, Finsupp.unique_single v₂]
          simp only [g, Finsupp.linearCombination_single]
          rw [Algebra.smul_def]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ hmem)
        have hlhs : T.d (πGraded (TauCeti.SignedSym.generator (E.prod O) (v₁, v₂))) = 0 := rfl
        have hrhs : πGraded (M.δ (v₁, v₂)) = Ideal.Quotient.mk I
            (fstMap (TauCeti.SignedSym.twoStageDifferential E O g (v₁, v₂))) := rfl
        exact hlhs.trans (hmk0.symm.trans hrhs.symm) }
  obtain ⟨φPoly, hφ_x, hinj_φ⟩ := evenUnit_toPoly_injective (K := K) hd_even hd_pos
  refine ⟨⟨π, fun n ↦ ⟨fun c₁ c₂ hc ↦ ?_, fun c ↦ ?_⟩⟩⟩
  · obtain ⟨z₁, hz₁, hdz₁, rfl⟩ := exists_rep_cohomology M.toCDGA c₁
    obtain ⟨z₂, hz₂, hdz₂, rfl⟩ := exists_rep_cohomology M.toCDGA c₂
    let z := z₁ - z₂
    have hz : z ∈ M.toCDGA.piece (n : ℤ) := sub_mem hz₁ hz₂
    have hdz : M.toCDGA.d z = 0 := by simp [z, hdz₁, hdz₂]
    have hmk := mkCohomologyClass_sub M.toCDGA hz₁ hz₂ hdz₁ hdz₂
    have hπz_zero : π z = 0 := by
      have h0 : mkCohomologyClass T (π z) (π.toGradedAlgHom.map_mem hz)
          (by rw [π.map_d, hdz, map_zero]) = 0 := by
        rw [← cohomologyLinearMap_mk π z hz hdz, hmk,
          (cohomologyLinearMap π n).map_sub, sub_eq_zero.mpr hc]
      obtain ⟨w, _, hdw⟩ := (mkCohomologyClass_eq_zero_iff T _ _).mp h0
      exact hdw.symm.trans (LinearMap.zero_apply w : (0 : T.Carrier →ₗ[K] T.Carrier) w = 0)
    obtain ⟨b, _, hzb⟩ := hspan hz
    have hdb : b * x ^ (r + 1) = 0 := by
      have h0 := hdz
      rw [hzb, map_add, hd_inl, zero_add, hd_inl_mul_y] at h0
      simpa [hfst_inl] using congrArg fstMap h0
    have hb0 : b = 0 := hinj_φ <| by
      rw [map_zero]
      have hmul0 : φPoly b * Polynomial.X ^ (r + 1) = 0 := by
        rw [← hφ_x, ← map_pow, ← map_mul, hdb, map_zero]
      exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero (r + 1) Polynomial.X_ne_zero)
    rw [hb0, map_zero, zero_mul, add_zero] at hzb
    have ha_mem_I : fstMap z ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (hπz_zero : Ideal.Quotient.mk I (fstMap z) = 0)
    have hex_mul : ∃ b₀ : TauCeti.SignedSym E, b₀ * x ^ (r + 1) = fstMap z := by
      refine Submodule.span_induction (fun u hu ↦ ?_) ⟨0, zero_mul _⟩
        (fun _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by rw [add_mul, hq₁, hq₂]⟩)
        (fun a' _ _ ⟨q₁, hq₁⟩ ↦ ⟨a' * q₁, by rw [smul_eq_mul, mul_assoc, hq₁]⟩) ha_mem_I
      rw [Set.mem_singleton_iff] at hu; exact ⟨1, by rw [one_mul, hu]⟩
    obtain ⟨b₀, hb₀⟩ := hex_mul
    let q_deg : ℤ := (n : ℤ) - 1 - d_odd
    let b_hom : TauCeti.SignedSym E := GradedRing.proj (TauCeti.signedSymPiece E) q_deg b₀
    have hb_hom_mem : b_hom ∈ TauCeti.signedSymPiece E q_deg := SetLike.coe_mem _
    have hxpow_mem : x ^ (r + 1) ∈ TauCeti.signedSymPiece E (d_odd + 1) :=
      hdeg ▸ evenUnitGen_pow_mem (2 * (d : ℤ)) (r + 1)
    have hb_hom_eq : b_hom * x ^ (r + 1) = fstMap z := by
      classical
      have hmem_z : fstMap z ∈ TauCeti.signedSymPiece E (n : ℤ) := fstMap.map_mem hz
      have hproj_z : GradedRing.proj (TauCeti.signedSymPiece E) (n : ℤ) (fstMap z) = fstMap z := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hmem_z]
      rw [← hproj_z, ← hb₀, ← DirectSum.sum_support_decompose (TauCeti.signedSymPiece E) b₀,
        Finset.sum_mul, map_sum]
      by_cases hq_in : q_deg ∈ (DirectSum.decompose (TauCeti.signedSymPiece E) b₀).support
      · rw [Finset.sum_eq_single q_deg]
        · have hmem_prod :
              (DirectSum.decompose (TauCeti.signedSymPiece E) b₀ q_deg : TauCeti.SignedSym E) *
                x ^ (r + 1) ∈ TauCeti.signedSymPiece E (n : ℤ) := by
            have hsum_deg : q_deg + (d_odd + 1) = (n : ℤ) := by omega
            exact hsum_deg ▸ SetLike.mul_mem_graded (SetLike.coe_mem _) hxpow_mem
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hmem_prod]; rfl
        · intro i _ hiq
          have hmem_i :
              (DirectSum.decompose (TauCeti.signedSymPiece E) b₀ i : TauCeti.SignedSym E) *
                x ^ (r + 1) ∈ TauCeti.signedSymPiece E (i + (d_odd + 1)) :=
            SetLike.mul_mem_graded (SetLike.coe_mem _) hxpow_mem
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ hmem_i (by omega)]
        · intro hnot; exact absurd hq_in hnot
      · have hb_hom0 : b_hom = 0 := by
          change
            (DirectSum.decompose (TauCeti.signedSymPiece E) b₀ q_deg : TauCeti.SignedSym E) = 0
          rw [DFinsupp.notMem_support_iff.mp hq_in, ZeroMemClass.coe_zero]
        rw [hb_hom0, zero_mul]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have hiq : i ≠ q_deg := fun h ↦ hq_in (h ▸ hi)
        have hmem_i :
            (DirectSum.decompose (TauCeti.signedSymPiece E) b₀ i : TauCeti.SignedSym E) *
              x ^ (r + 1) ∈ TauCeti.signedSymPiece E (i + (d_odd + 1)) :=
          SetLike.mul_mem_graded (SetLike.coe_mem _) hxpow_mem
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ hmem_i (by omega)]
    have hu_mem : inlMap b_hom * y ∈ M.toCDGA.piece ((n : ℤ) - 1) := by
      have hdeg_u : q_deg + d_odd = (n : ℤ) - 1 := by omega
      exact hdeg_u ▸
        SetLike.mul_mem_graded (A := TauCeti.signedSymPiece (E.prod O))
          (inlMap.map_mem hb_hom_mem) hy_mem
    have hz_class0 : mkCohomologyClass M.toCDGA z hz hdz = 0 :=
      (mkCohomologyClass_eq_zero_iff M.toCDGA _ _).mpr
        ⟨inlMap b_hom * y, hu_mem, by rw [hd_inl_mul_y, hb_hom_eq, ← hzb]⟩
    exact sub_eq_zero.mp (hmk.symm.trans hz_class0)
  · obtain ⟨w, hw, _, rfl⟩ := exists_rep_cohomology T c
    obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hw
    refine ⟨mkCohomologyClass M.toCDGA (inlMap a) (inlMap.map_mem ha) (hd_inl a), ?_⟩
    rw [cohomologyLinearMap_mk]; congr 1
    exact congrArg (Ideal.Quotient.mk I) (hfst_inl a)

end EvenTruncatedPoly

/-- The canonical minimal Sullivan algebra $(\Lambda(x_{2k}, y_{4k-1}),\, dx = 0,\, dy = x^2)$ of
an even-dimensional sphere $S^{2k}$ ($k \ge 1$), wrapping
`TauCeti.SignedSym.evenSphereDifferential`. -/
def evenSphereMinimalAlgebra (K : Type u) [CommRing K] (k : ℕ) (hk : 1 ≤ k) :
    MinimalSullivanAlgebra K where
  Gen := (Unit →₀ K) × (Unit →₀ K)
  grading :=
    (TauCeti.SignedSym.evenSphereEvenGrading K k).prod (TauCeti.SignedSym.evenSphereOddGrading K k)
  piece_nonpos _ hp := TauCeti.SignedSym.evenSphereGrading_piece_eq_bot_of_nonpos hk hp
  δ := TauCeti.SignedSym.evenSphereDifferential K k
  isHomogeneous_δ := TauCeti.SignedSym.isHomogeneous_evenSphereDifferential k
  isDG := TauCeti.SignedSym.isDGAlgebra_evenSphereDifferential k
  isMinimal := TauCeti.SignedSym.isMinimalDifferential_evenSphereDifferential k
  isNilpotent := isSullivanNilpotent_twoStageDifferential _ _ _

/-- The truncated polynomial cohomology CDGA $K[u_{2k}]/(u_{2k}^2)$ ($d = 0$) of an
even-dimensional sphere $S^{2k}$ ($k \ge 1$). -/
abbrev evenSphereCohomologyCdga (K : Type u) [CommRing K] (k : ℕ) (hk : 1 ≤ k) : CochainCDGA K :=
  truncatedEvenPolyCdga K k 1 hk

/-- **Minimal Sullivan Model of Even Spheres** (Félix–Halperin–Thomas, *Rational Homotopy Theory*,
GTM 205, Example 12.2): for $k \ge 1$, $H^*(S^{2k}; K) = K[u_{2k}]/(u_{2k}^2)$ has minimal Sullivan
model $(\Lambda(x_{2k}, y_{4k-1}),\, dx_{2k} = 0,\, dy_{4k-1} = x_{2k}^2)$ with one generator in
degree $2k$ and one generator in degree $4k - 1$, and both CDGAs are strictly formal. -/
theorem minimalModel_evenSphere {K : Type u} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (QuasiIso (evenSphereMinimalAlgebra K k hk).toCDGA
      (evenSphereCohomologyCdga K k hk)) ∧
      IsFormalCdga (evenSphereMinimalAlgebra K k hk).toCDGA ∧
      IsFormalCdga (evenSphereCohomologyCdga K k hk) ∧
      (∀ p : ℤ, Module.finrank K ((evenSphereMinimalAlgebra K k hk).grading.piece p) =
        if p = 2 * (k : ℤ) ∨ p = 4 * (k : ℤ) - 1 then 1 else 0) := by
  obtain ⟨q⟩ := twoStageEvenTruncated_quasiIso (K := K) k 1 hk (le_refl 1) (4 * (k : ℤ) - 1)
    (by push_cast; ring) (TauCeti.SignedSym.isHomogeneous_evenSphereOddMap k)
  let qT := quasiIsoCohomologyCdgaOfZeroDiff (evenSphereCohomologyCdga K k hk) rfl
  let qCohT := q.trans qT
  let qCohM := qCohT.trans q.cohomologyCdgaSymm
  refine ⟨⟨q⟩,
    ⟨evenSphereMinimalAlgebra K k hk, ⟨QuasiIso.refl _⟩, ⟨qCohM⟩⟩,
    ⟨evenSphereMinimalAlgebra K k hk, ⟨q⟩, ⟨qCohT⟩⟩,
    fun p ↦ ?_⟩
  change Module.finrank K
    (((TauCeti.SignedSym.evenSphereEvenGrading K k).prod
      (TauCeti.SignedSym.evenSphereOddGrading K k)).piece p) = _
  have hev : (TauCeti.SignedSym.evenSphereEvenGrading K k).piece p =
      (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ 2 * (k : ℤ))).piece p := rfl
  have hod : (TauCeti.SignedSym.evenSphereOddGrading K k).piece p =
      (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ 4 * (k : ℤ) - 1)).piece p := rfl
  rw [TauCeti.InternalGrading.prod_piece, (submoduleProdLinearEquiv _ _).finrank_eq,
    Module.finrank_prod, hev, hod, finrank_finsuppUnit_piece, finrank_finsuppUnit_piece]
  split_ifs <;> omega

/-- The canonical minimal Sullivan algebra $(\Lambda(x_2, y_{2n+1}),\, dx_2 = 0,\, dy_{2n+1} =
x_2^{n+1})$ of complex projective space $\mathbb{C}P^n$ ($n \ge 1$), wrapping
`TauCeti.SignedSym.complexProjDifferential`. -/
def complexProjMinimalAlgebra (K : Type u) [CommRing K] (n : ℕ) (hn : 1 ≤ n) :
    MinimalSullivanAlgebra K where
  Gen := (Unit →₀ K) × (Unit →₀ K)
  grading :=
    (TauCeti.SignedSym.complexProjEvenGrading K).prod
      (TauCeti.SignedSym.complexProjOddGrading K n)
  piece_nonpos _ hp := TauCeti.SignedSym.complexProjGrading_piece_eq_bot_of_nonpos n hp
  δ := TauCeti.SignedSym.complexProjDifferential K n
  isHomogeneous_δ := TauCeti.SignedSym.isHomogeneous_complexProjDifferential n
  isDG := TauCeti.SignedSym.isDGAlgebra_complexProjDifferential n
  isMinimal := TauCeti.SignedSym.isMinimalDifferential_complexProjDifferential_of_one_le hn
  isNilpotent := isSullivanNilpotent_twoStageDifferential _ _ _

/-- The truncated polynomial cohomology CDGA $K[u_2]/(u_2^{n+1})$ ($d = 0$) of complex projective
space $\mathbb{C}P^n$. -/
abbrev complexProjCohomologyCdga (K : Type u) [CommRing K] (n : ℕ) : CochainCDGA K :=
  truncatedEvenPolyCdga K 1 n (le_refl 1)

/-- **Minimal Sullivan Model of Complex Projective Spaces** (Félix–Halperin–Thomas, *Rational
Homotopy Theory*, GTM 205, Example 12.2): for $n \ge 1$,
$H^*(\mathbb{C}P^n; K) = K[u_2]/(u_2^{n+1})$ has minimal Sullivan model
$(\Lambda(x_2, y_{2n+1}),\, dx_2 = 0,\, dy_{2n+1} = x_2^{n+1})$ with generators in degrees $2$ and
$2n + 1$, and both CDGAs are strictly formal. -/
theorem minimalModel_complexProjective {K : Type u} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (QuasiIso (complexProjMinimalAlgebra K n hn).toCDGA
      (complexProjCohomologyCdga K n)) ∧
      IsFormalCdga (complexProjMinimalAlgebra K n hn).toCDGA ∧
      IsFormalCdga (complexProjCohomologyCdga K n) ∧
      (∀ p : ℤ, Module.finrank K ((complexProjMinimalAlgebra K n hn).grading.piece p) =
        if p = 2 ∨ p = 2 * (n : ℤ) + 1 then 1 else 0) := by
  obtain ⟨q⟩ := twoStageEvenTruncated_quasiIso (K := K) 1 n (le_refl 1) hn (2 * (n : ℤ) + 1)
    (by push_cast; ring) (TauCeti.SignedSym.isHomogeneous_complexProjOddMap n)
  let qT := quasiIsoCohomologyCdgaOfZeroDiff (complexProjCohomologyCdga K n) rfl
  let qCohT := q.trans qT
  let qCohM := qCohT.trans q.cohomologyCdgaSymm
  refine ⟨⟨q⟩,
    ⟨complexProjMinimalAlgebra K n hn, ⟨QuasiIso.refl _⟩, ⟨qCohM⟩⟩,
    ⟨complexProjMinimalAlgebra K n hn, ⟨q⟩, ⟨qCohT⟩⟩,
    fun p ↦ ?_⟩
  change Module.finrank K
    (((TauCeti.SignedSym.complexProjEvenGrading K).prod
      (TauCeti.SignedSym.complexProjOddGrading K n)).piece p) = _
  have hev : (TauCeti.SignedSym.complexProjEvenGrading K).piece p =
      (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ (2 : ℤ))).piece p := rfl
  have hod : (TauCeti.SignedSym.complexProjOddGrading K n).piece p =
      (TauCeti.InternalGrading.finsupp K (fun _ : Unit ↦ 2 * (n : ℤ) + 1)).piece p := rfl
  rw [TauCeti.InternalGrading.prod_piece, (submoduleProdLinearEquiv _ _).finrank_eq,
    Module.finrank_prod, hev, hod, finrank_finsuppUnit_piece, finrank_finsuppUnit_piece]
  split_ifs <;> omega

end ClassicalModels

end RationalHomotopy
