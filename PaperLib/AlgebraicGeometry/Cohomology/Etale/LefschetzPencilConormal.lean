/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilBase
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Dominant
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Étale Frames, Veronese ODP Tangency, Conormal Bundles, and Algebraic Biduality

Purely algebraic core of the Veronese dual-variety construction (*SGA 7 II*, Exposé XVII, §§1–3)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): column-minor extraction,
local étale frames and commuting dual derivations, characteristic-free (including char `2`)
even-dimension Veronese ordinary double point (ODP) tangency witnesses, universal conormal
polynomial bundles, algebraic biduality `Φ(∂_r Δ) = v_r · Φ(∂_{r₀} Δ)`, Chevalley dominance, and
non-ODP avoidance.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing PaperLib
open CommRingCat (ofHom)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators LinearAlgebra.Projectivization Matrix TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Étale Frames, Veronese ODP Tangency, and Conormal Biduality -/
section ConormalAndBiduality

/-- Extract an invertible `k × k` column submatrix when the columns of `M` span `K^k`. -/
theorem exists_submatrix_det_ne_zero_of_span_top {K : Type*} [Field K] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (hspan : Submodule.span K (Set.range M.col) = ⊤) :
    ∃ I : Fin k ↪ Fin m, (M.submatrix id I).det ≠ 0 := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.col)
  let _ : Fintype s := ((Set.finite_range _).subset hs_sub).fintype
  have hs_card : Fintype.card s = k := by
    have h := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan, finrank_top,
      Module.finrank_pi, Fintype.card_fin] at h; exact h.symm
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  choose f hf using fun j : Fin k ↦ hs_sub (e j).2
  refine ⟨⟨f, fun i j h ↦ e.injective (Subtype.ext (by rw [← hf i, ← hf j, h]))⟩, ?_⟩
  have hli : LinearIndependent K (M.submatrix id f)ᵀ.row := by
    rw [show (M.submatrix id f)ᵀ.row = fun j ↦ (e j).1 from
      funext fun j ↦ funext fun r ↦ congrFun (hf j) r]; exact hs_li.comp e e.injective
  rw [← Matrix.det_transpose]
  have hu := Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- Dual derivations `D u = (b.coord u) ∘ d` for a coordinate basis `b u = d(t u)` of `Ω[B⁄K]`
satisfy `D u (t v) = δ_{uv}` and pairwise commute. -/
theorem dual_derivations_comm {K B : Type} [Field K] [CommRing B] [Algebra K B] {d : ℕ}
    (t : Fin d → B) (b : Module.Basis (Fin d) B Ω[B⁄K])
    (hb : ∀ u, b u = KaehlerDifferential.D K B (t u)) :
    let D : Fin d → Derivation K B B := fun u ↦ (b.coord u).compDer (KaehlerDifferential.D K B)
    (∀ u v, D u (t v) = if u = v then 1 else 0) ∧ (∀ u v a, D u (D v a) = D v (D u a)) := by
  intro D
  have hdt (u v : Fin d) : D u (t v) = if u = v then 1 else 0 := by
    change b.repr (KaehlerDifferential.D K B (t v)) u = _
    rw [← hb v, b.repr_self, Finsupp.single_apply]; simp [eq_comm]
  refine ⟨hdt, fun u v a ↦ ?_⟩
  let δ : Derivation K B B :=
    { toFun := fun x ↦ D u (D v x) - D v (D u x)
      map_add' := fun x y ↦ by simp only [map_add]; ring
      map_smul' := fun c x ↦ by simp only [Derivation.map_smul, smul_sub, RingHom.id_apply]
      leibniz' := fun x y ↦ by
        change D u (D v (x * y)) - D v (D u (x * y)) =
          x • (D u (D v y) - D v (D u y)) + y • (D u (D v x) - D v (D u x))
        simp only [Derivation.leibniz, map_add, smul_eq_mul]; ring
      map_one_eq_zero' := by simp }
  have hδ0 : δ.liftKaehlerDifferential = 0 := b.ext fun w ↦ by
    rw [hb w, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
    change D u (D v (t w)) - D v (D u (t w)) = 0; rw [hdt v w, hdt u w]; split_ifs <;> simp
  exact sub_eq_zero.mp (by
    change δ a = 0; rw [← δ.liftKaehlerDifferential_comp_D, hδ0, LinearMap.zero_apply])

/-- Local étale coordinate frame around a maximal ideal `m` of a smooth `K`-algebra `A` of relative
dimension `d`: produces `g ∉ m`, `ev : A[1/g] →ₐ[K] K`, centered coordinates `t : Fin d → A[1/g]`,
and an étale `K`-basis `b u = d(t u)` of `Ω[A[1/g]⁄K]`. -/
theorem exists_etale_frame_away {K A : Type} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] {d : ℕ} [hsm : Algebra.SmoothOfRelativeDimension d K A]
    (m : Ideal A) [m.IsMaximal] :
    ∃ (g : A) (_ : g ∉ m),
      let B := Localization.Away g
      ∃ (ev : B →ₐ[K] K) (t : Fin d → B) (b : Module.Basis (Fin d) B Ω[B⁄K]),
        (∀ a : A, ev (algebraMap A B a) = 0 ↔ a ∈ m) ∧
        (∀ u, ev (t u) = 0) ∧
        (∀ u, b u = KaehlerDifferential.D K B (t u)) ∧
        (MvPolynomial.aeval (R := K) t).toRingHom.Etale := by
  classical
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  have _ : Algebra.FiniteType K A := inferInstance
  obtain ⟨evA, hevA⟩ := exists_algHom_ker_eq_of_isMaximal (K := K) m
  obtain ⟨S, hS_top, hS_sm⟩ := hsm.exists_span_eq_top
  obtain ⟨g, hgS, hgm⟩ : ∃ g ∈ S, g ∉ m := by
    by_contra! hall
    exact Ideal.IsPrime.ne_top inferInstance (eq_top_iff.mpr (hS_top ▸ Ideal.span_le.mpr hall))
  let B := Localization.Away g; have hst := hS_sm g hgS
  have _ : Algebra.Smooth K B := Algebra.SmoothOfRelativeDimension.smooth (R := K) (S := B) d
  have hg_u : IsUnit (evA.toRingHom g) :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ hgm (hevA ▸ RingHom.mem_ker.mpr h0)
  let ev : B →ₐ[K] K :=
    { IsLocalization.Away.lift g (g := evA.toRingHom) hg_u with
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift g hg_u (algebraMap A B (algebraMap K A c)) = c
        rw [IsLocalization.Away.lift_eq]; exact evA.commutes c }
  obtain ⟨φ, hφC, hφ_et⟩ :=
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr hst).exists_etale_mvPolynomial
  let φA : MvPolynomial (Fin d) K →ₐ[K] B := { φ with commutes' := RingHom.congr_fun hφC }
  let c (u : Fin d) : K := ev (φA (X u)); let t (u : Fin d) : B := φA (X u) - algebraMap K B (c u)
  let τ : MvPolynomial (Fin d) K ≃ₐ[K] MvPolynomial (Fin d) K :=
    AlgEquiv.ofAlgHom (aeval fun u ↦ X u - C (c u)) (aeval fun u ↦ X u + C (c u))
      (MvPolynomial.algHom_ext fun u ↦ by simp) (MvPolynomial.algHom_ext fun u ↦ by simp)
  have ht_et : (aeval (R := K) t).toRingHom.Etale := by
    rw [show aeval (R := K) t = φA.comp τ.toAlgHom from MvPolynomial.algHom_ext fun u ↦ by
      simp [τ, t]]
    exact RingHom.Etale.respectsIso.2 _ τ.toRingEquiv hφ_et
  let _ : Algebra (MvPolynomial (Fin d) K) B := (aeval (R := K) t).toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin d) K) B :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (aeval_C t r).symm
  have _ : Algebra.Etale (MvPolynomial (Fin d) K) B := RingHom.etale_algebraMap.mp ht_et
  let b := TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin d) K) B
    (KaehlerDifferential.mvPolynomialBasis K (Fin d))
  refine ⟨g, hgm, ev, t, b, fun a ↦ ?_, fun u ↦ by
      change ev (φA (X u) - algebraMap K B (c u)) = 0
      rw [map_sub, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self],
    fun u ↦ ?_, ht_et⟩
  · change IsLocalization.Away.lift g hg_u (algebraMap A B a) = 0 ↔ a ∈ m
    rw [IsLocalization.Away.lift_eq, ← hevA]; rfl
  · simp [b, KaehlerDifferential.mvPolynomialBasis_apply, RingHom.algebraMap_toAlgebra]; rfl

/-- An irreducible homogeneous polynomial of positive degree over an algebraically closed field has
at least one nonzero partial derivative (even when `char K ∣ deg Δ`). -/
theorem exists_pderiv_ne_zero_of_irreducible {K : Type*} [Field K] [IsAlgClosed K]
    {M δ : ℕ} {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ : Irreducible Δ)
    (hΔ_hom : Δ.IsHomogeneous δ) (hδ : 1 ≤ δ) :
    ∃ r : Fin (M + 1), pderiv r Δ ≠ 0 := by
  by_cases hdvd : ringChar K ∣ δ
  · rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · have _ : Fact (ringChar K).Prime := ⟨hp⟩
      have _ : CharP K (ringChar K) := ⟨ringChar.spec K⟩
      by_contra! hall
      obtain ⟨g, hgp⟩ := MvPolynomial.exists_pow_eq_of_forall_pderiv_eq_zero hall
      have hp2 : 2 ≤ ringChar K := hp.two_le
      have hfac : Δ = g * g ^ (ringChar K - 1) := by
        rw [← pow_succ', show ringChar K - 1 + 1 = ringChar K by omega, hgp]
      rcases hΔ.isUnit_or_isUnit hfac with hu | hu
      · exact hΔ.not_isUnit (hgp ▸ hu.pow (ringChar K))
      · exact hΔ.not_isUnit (hgp ▸ ((isUnit_pow_iff (by omega)).mp hu).pow (ringChar K))
    · rw [h0, zero_dvd_iff] at hdvd; omega
  · exact MvPolynomial.exists_pderiv_ne_zero_of_not_ringChar_dvd hdvd
      (f := ⟨Δ, (MvPolynomial.mem_homogeneousSubmodule δ Δ).mpr hΔ_hom⟩)
      fun h0 ↦ hΔ.ne_zero (congrArg Subtype.val h0)

/-- Characteristic-free (including char `2`) even-dimension Veronese tangency pivot and ordinary
double point construction on any smooth étale-framed affine chart `A` of dimension `d = 2(m + 1)`.
-/
theorem exists_veronese_odp_and_tangency {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n d_v m : ℕ} (hdv : 2 ≤ d_v) (l₀ : Fin (n + 1)) (ev₀ : A →ₐ[K] K)
    (t : Fin (2 * (m + 1)) → A) (b : Module.Basis (Fin (2 * (m + 1))) A Ω[A⁄K])
    (_hb : ∀ u, b u = KaehlerDifferential.D K A (t u)) (z : Fin n → A)
    (hz_span : Submodule.span A (Set.range fun a ↦ KaehlerDifferential.D K A (z a)) = ⊤) :
    let d := 2 * (m + 1)
    let D : Fin d → Derivation K A A := fun u ↦ (b.coord u).compDer (KaehlerDifferential.D K A)
    let M_dim := TauCeti.veroneseDim (n + 1) d_v
    let v : Fin M_dim → A := fun r ↦
      ∏ a : Fin n, z a ^ TauCeti.veroneseExponent (n + 1) d_v r (l₀.succAbove a)
    let r₀ : Fin M_dim :=
      (TauCeti.veroneseExponentEquiv (n + 1) d_v).symm
        ⟨Pi.single l₀ d_v, Fintype.sum_pi_single' l₀ d_v⟩
    v r₀ = 1 ∧
    ∃ (I_piv : Fin (d + 1) ↪ Fin M_dim) (H₀ : Fin M_dim → K),
      (Matrix.of fun (row col : Fin (d + 1)) ↦
        Fin.cases (motive := fun _ ↦ K) (ev₀ (v (I_piv col)))
          (fun u ↦ ev₀ (D u (v (I_piv col)))) row).det ≠ 0 ∧
      ev₀ (∑ r, H₀ r • v r) = 0 ∧
      (∀ u : Fin d, ev₀ (D u (∑ r, H₀ r • v r)) = 0) ∧
      (Matrix.of fun u w : Fin d ↦ ev₀ (D u (D w (∑ r, H₀ r • v r)))).det ≠ 0 := by
  classical
  intro d D M_dim v r₀
  have hvr₀ : v r₀ = 1 := Finset.prod_eq_one fun a _ ↦ by
    simp [r₀, TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fin.succAbove_ne]
  let J_z : Matrix (Fin d) (Fin n) K := Matrix.of fun u a ↦ ev₀ (D u (z a))
  have hJz_row : Submodule.span K (Set.range J_z.col) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hmem : (∑ u : Fin d, algebraMap K A (w u) • b u) ∈
        Submodule.span A (Set.range fun a ↦ KaehlerDifferential.D K A (z a)) := hz_span ▸ trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    have hsum : w = ∑ a : Fin n, ev₀ (c a) • J_z.col a := by
      ext u; have hu := congrArg (fun ω ↦ ev₀ (b.coord u ω)) hc
      have hR : ev₀ (b.coord u (∑ x : Fin d, algebraMap K A (w x) • b x)) = w u := by
        rw [map_sum, map_sum, Finset.sum_eq_single u
          (fun x _ hxu ↦ by
            rw [LinearMap.map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hxu.symm,
              smul_zero, map_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [LinearMap.map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, AlgHom.commutes]; rfl
      rw [hR] at hu; rw [← hu, Finsupp.sum, map_sum, map_sum]
      simp only [LinearMap.map_smul, smul_eq_mul, map_mul, Finset.sum_apply, Pi.smul_apply, J_z,
        Matrix.col_apply, Matrix.of_apply]
      exact Finset.sum_subset (Finset.subset_univ c.support) fun a _ ha ↦ by
        rw [Finsupp.notMem_support_iff.mp ha, map_zero, zero_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨a_piv, hM₀_det⟩ := exists_submatrix_det_ne_zero_of_span_top J_z hJz_row
  let M₀ : Matrix (Fin d) (Fin d) K := J_z.submatrix id a_piv
  let α₁ (w : Fin d) : Fin (n + 1) → ℕ :=
    Pi.single l₀ (d_v - 1) + Pi.single (l₀.succAbove (a_piv w)) 1
  have hα₁_sum (w : Fin d) : ∑ i, α₁ w i = d_v := by
    simp only [α₁, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']; omega
  let r₁ (w : Fin d) : Fin M_dim :=
    (TauCeti.veroneseExponentEquiv (n + 1) d_v).symm ⟨α₁ w, hα₁_sum w⟩
  have hvr₁ (w : Fin d) : v (r₁ w) = z (a_piv w) := by
    dsimp only [v]
    rw [Finset.prod_eq_single (a_piv w) (fun a _ ha ↦ by
        simp [r₁, α₁, TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fin.succAbove_ne, ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [r₁, α₁, TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fin.succAbove_ne]
  let I_piv : Fin (d + 1) ↪ Fin M_dim :=
    ⟨Fin.cases r₀ r₁, fun i j ↦ by
      have hne_r0 (w : Fin d) (h : r₀ = r₁ w) : False := by
        have h0 := congrFun (congrArg (TauCeti.veroneseExponent (n + 1) d_v) h) l₀
        simp [r₀, r₁, α₁, TauCeti.veroneseExponent_veroneseExponentEquiv_symm,
          (Fin.succAbove_ne l₀ _).symm] at h0; omega
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · rfl
      · exact (hne_r0 j' hij).elim
      · exact (hne_r0 i' hij.symm).elim
      · congr 1; apply a_piv.injective; by_contra hne
        have h := congrFun (congrArg (TauCeti.veroneseExponent (n + 1) d_v) hij)
          (l₀.succAbove (a_piv i'))
        simp [r₁, α₁, TauCeti.veroneseExponent_veroneseExponentEquiv_symm, Fin.succAbove_ne,
          hne] at h⟩
  have hP_det : (Matrix.of fun (row col : Fin (d + 1)) ↦
      Fin.cases (motive := fun _ ↦ K) (ev₀ (v (I_piv col)))
        (fun u ↦ ev₀ (D u (v (I_piv col)))) row).det ≠ 0 := by
    let P_K : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun row col ↦
      Fin.cases (motive := fun _ ↦ K) (ev₀ (v (I_piv col)))
        (fun u ↦ ev₀ (D u (v (I_piv col)))) row
    rw [Matrix.det_succ_column_zero P_K, Finset.sum_eq_single (0 : Fin (d + 1))
      (fun i _ hi ↦ let ⟨u, hu⟩ := Fin.exists_succ_eq.mpr hi
        by subst hu; simp [P_K, show I_piv 0 = r₀ from rfl, hvr₀])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simpa [show P_K 0 0 = 1 by simp [P_K, show I_piv 0 = r₀ from rfl, hvr₀],
      show P_K.submatrix Fin.succ Fin.succ = M₀ by
        ext u w; simp [P_K, M₀, J_z, show I_piv w.succ = r₁ w from rfl, hvr₁]] using hM₀_det
  let L_form (w : Fin d) : MvPolynomial (Fin (n + 1)) K :=
    X (l₀.succAbove (a_piv w)) - C (ev₀ (z (a_piv w))) * X l₀
  let F₀ : MvPolynomial (Fin (n + 1)) K :=
    X l₀ ^ (d_v - 2) * ∑ k : Fin (m + 1),
      L_form ⟨2 * k.1, by omega⟩ * L_form ⟨2 * k.1 + 1, by omega⟩
  have hF₀_hom : F₀.IsHomogeneous d_v := by
    have hL (w : Fin d) : (L_form w).IsHomogeneous 1 :=
      (isHomogeneous_X K _).sub (isHomogeneous_C_mul_X _ _)
    have h1 := (isHomogeneous_X_pow (R := K) l₀ (d_v - 2)).mul
      (IsHomogeneous.sum (Finset.univ : Finset (Fin (m + 1)))
        (fun k : Fin (m + 1) ↦ L_form ⟨2 * k.1, by omega⟩ * L_form ⟨2 * k.1 + 1, by omega⟩) 2
        fun k _ ↦ (hL _).mul (hL _))
    rwa [show d_v - 2 + 2 = d_v by omega] at h1
  let H₀ (r : Fin M_dim) : K :=
    F₀.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d_v r))
  let g_w (w : Fin d) : A := z (a_piv w) - algebraMap K A (ev₀ (z (a_piv w)))
  have hf₀_eq : ∑ r, H₀ r • v r = ∑ k : Fin (m + 1),
      g_w ⟨2 * k.1, by omega⟩ * g_w ⟨2 * k.1 + 1, by omega⟩ := by
    rw [← show aeval (Fin.insertNth l₀ (1 : A) z) F₀ =
        ∑ k : Fin (m + 1), g_w ⟨2 * k.1, by omega⟩ * g_w ⟨2 * k.1 + 1, by omega⟩ by
      simp [F₀, L_form, g_w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]]
    conv_rhs => rw [F₀.as_sum, map_sum]
    let term (s : Fin (n + 1) →₀ ℕ) : A :=
      aeval (Fin.insertNth l₀ (1 : A) z) (monomial s (F₀.coeff s))
    have hterm (r : Fin M_dim) : H₀ r • v r =
        term (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent (n + 1) d_v r)) := by
      dsimp only [term, H₀]; rw [aeval_monomial, Algebra.smul_def]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succAbove _ l₀]
      simp [v, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [hterm]
    rw [(Finset.sum_image fun _ _ _ _ h ↦ TauCeti.veroneseExponent_injective d_v
      (Finsupp.equivFunOnFinite.symm.injective h)).symm]
    refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s _ hs ↦ by
      simp [term, notMem_support_iff.mp hs])).symm
    have hdeg : ∑ i, s i = d_v := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hF₀_hom (mem_support_iff.mp hs)
    refine Finset.mem_image.mpr ⟨(TauCeti.veroneseExponentEquiv (n + 1) d_v).symm ⟨s, hdeg⟩,
      Finset.mem_univ _, ?_⟩
    ext i; simp [TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
  have hgw0 (w : Fin d) : ev₀ (g_w w) = 0 := by simp [g_w]
  have hDgw (u w : Fin d) : D u (g_w w) = D u (z (a_piv w)) := by simp [g_w]
  refine ⟨hvr₀, I_piv, H₀, hP_det,
    by rw [hf₀_eq, map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hgw0],
    fun u ↦ by
      rw [hf₀_eq, map_sum, map_sum]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Derivation.leibniz, hgw0], ?_⟩
  let σf (i : Fin d) : Fin d :=
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩
  let σ : Equiv.Perm (Fin d) :=
    ⟨σf, σf, fun i ↦ Fin.ext (by have := i.2; dsimp only [σf]; split_ifs <;> omega),
      fun i ↦ Fin.ext (by have := i.2; dsimp only [σf]; split_ifs <;> omega)⟩
  have hH_eq : (Matrix.of fun u w : Fin d ↦ ev₀ (D u (D w (∑ r, H₀ r • v r)))) =
      M₀ * (Matrix.of fun i j : Fin d ↦ if σ i = j then (1 : K) else 0) * M₀ᵀ := by
    ext u w
    have hRHS : (M₀ * (Matrix.of fun i j : Fin d ↦ if σ i = j then (1 : K) else 0) * M₀ᵀ) u w =
        ∑ x : Fin d, M₀ u x * M₀ w (σ x) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, mul_ite, mul_one,
        mul_zero]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]; simp
    have hpair : ∑ x : Fin d, M₀ u x * M₀ w (σ x) =
        ∑ k : Fin (m + 1), (M₀ u ⟨2 * k.1, by omega⟩ * M₀ w ⟨2 * k.1 + 1, by omega⟩ +
          M₀ u ⟨2 * k.1 + 1, by omega⟩ * M₀ w ⟨2 * k.1, by omega⟩) := by
      let e2 : Fin (m + 1) × Fin 2 ≃ Fin d :=
        { toFun := fun ⟨k, j⟩ ↦ ⟨2 * k.1 + j.1, by omega⟩
          invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
          left_inv := fun ⟨k, j⟩ ↦
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]
      change M₀ u ⟨2 * k.1, by omega⟩ * M₀ w (σ ⟨2 * k.1, by omega⟩) +
          M₀ u ⟨2 * k.1 + 1, by omega⟩ * M₀ w (σ ⟨2 * k.1 + 1, by omega⟩) = _
      rw [show σ ⟨2 * k.1, by omega⟩ = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext (by simp [σ, σf]),
        show σ ⟨2 * k.1 + 1, by omega⟩ = ⟨2 * k.1, by omega⟩ from Fin.ext (by simp [σ, σf])]
    rw [hRHS, hpair]
    simp only [Matrix.of_apply, hf₀_eq, map_sum, Derivation.leibniz, smul_eq_mul, map_add,
      map_mul, hgw0, zero_mul, zero_add, hDgw]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [M₀, J_z]; ring
  rw [hH_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (Matrix.of fun i j : Fin d ↦ if σ i = j then (1 : K) else 0) =
      (1 : Matrix (Fin d) (Fin d) K).submatrix σ id from by ext i j; simp [Matrix.one_apply],
    Matrix.det_permute, Matrix.det_one, mul_one]
  have hsign : (Equiv.Perm.sign σ : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_ne_zero (mul_ne_zero hM₀_det hsign) hM₀_det

private lemma derivation_comp_mvPoly {K C : Type*} [CommRing K] [CommRing C] [Algebra K C]
    {ι : Type*} [Fintype ι] (Φ : MvPolynomial ι K →ₐ[K] C) (δ : Derivation K C C)
    (p : MvPolynomial ι K) : δ (Φ p) = ∑ r : ι, Φ (pderiv r p) * δ (Φ (X r)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p j ih =>
    have hp (r : ι) : pderiv r (p * X j) = pderiv r p * X j + p * if r = j then 1 else 0 := by
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, mul_comm (X j), Pi.single_apply,
        add_comm]; simp only [eq_comm]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih, hp, map_add, Finset.mul_sum,
      add_mul, Finset.sum_add_distrib, apply_ite Φ, map_zero, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Nonzero-element avoidance on a finite-type domain `C / K` of Krull dim `M` with `Φ : K[H] → C`
killing an irreducible `Δ` (`dim(K[H] / (Δ)) = M`): any `h ≠ 0` in `C` is killed at all `K`-points
by some `B_h : K[H]` not divisible by `Δ`. -/
theorem exists_avoid_poly_of_ker_mem {K C : Type} [Field K] [CommRing C] [IsDomain C]
    [Algebra K C] [Algebra.FiniteType K C] {M : ℕ}
    (hdimC : ringKrullDim C = (M : WithBot ℕ∞))
    (Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C)
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ) (hΔ_ker : Φ Δ = 0)
    (hdimQ : ringKrullDim (MvPolynomial (Fin (M + 1)) K ⧸ Ideal.span {Δ}) = (M : WithBot ℕ∞))
    {h : C} (hh : h ≠ 0) :
    ∃ B_h : MvPolynomial (Fin (M + 1)) K, ¬ Δ ∣ B_h ∧
      ∀ ψ : C →ₐ[K] K, ψ h = 0 → eval (fun r ↦ ψ (Φ (X r))) B_h = 0 := by
  classical
  have hΔ_prime : Prime Δ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hΔ_irr
  by_cases hker : RingHom.ker Φ.toRingHom = Ideal.span {Δ}
  · have _ : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing C (Ideal.span {h})
    have hexQ (Q : Ideal C) (hQ : Q ∈ (Ideal.span {h}).minimalPrimes) :
        ∃ b : MvPolynomial (Fin (M + 1)) K, ¬ Δ ∣ b ∧ Φ b ∈ Q := by
      have _ : Q.IsPrime := hQ.1.1
      have hQne : Q ≠ ⊥ := fun hbot ↦ hh (Ideal.mem_bot.mp
        (show h ∈ (⊥ : Ideal C) from hbot ▸ hQ.1.2 (Ideal.mem_span_singleton_self h)))
      have hQht : (1 : ℕ∞) ≤ Q.height :=
        Order.one_le_iff_ne_zero.mpr (Q.height_eq_zero_iff_eq_bot.not.mpr hQne)
      have hsumQ := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Q; rw [hdimC] at hsumQ
      have hdim_lt : ringKrullDim (C ⧸ Q) < (M : WithBot ℕ∞) := by
        cases hq : ringKrullDim (C ⧸ Q) with
        | bot => exact WithBot.bot_lt_coe _
        | coe n =>
          rw [hq] at hsumQ
          have hne_top : Q.height ≠ ⊤ := fun ht ↦ by
            rw [ht] at hsumQ
            exact ENat.top_ne_natCast M (by simpa using WithBot.coe_injective hsumQ)
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
          have hk1 : 1 ≤ k := by rw [← hk] at hQht; exact_mod_cast hQht
          rw [← hk] at hsumQ
          cases n with
          | top =>
            exact absurd (by simpa using WithBot.coe_injective hsumQ : (⊤ : ℕ∞) = (M : ℕ∞))
              (ENat.top_ne_natCast M)
          | coe dQ =>
            have h1 : (k : ℕ∞) + (dQ : ℕ∞) = (M : ℕ∞) := WithBot.coe_injective hsumQ
            rw [← Nat.cast_add] at h1; have hdQ : k + dQ = M := Nat.cast_injective h1
            exact WithBot.coe_lt_coe.mpr (by exact_mod_cast (show dQ < M by omega))
      by_contra! hall
      let ψQ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C ⧸ Q := (Ideal.Quotient.mkₐ K Q).comp Φ
      have hkerQ : Ideal.span {Δ} = RingHom.ker ψQ.rangeRestrict := le_antisymm
        ((Ideal.span_singleton_le_iff_mem _).mpr (Subtype.ext (by simp [ψQ, hΔ_ker])))
        fun b hb ↦ by
          by_contra hnb
          exact hall b (fun hd ↦ hnb (Ideal.mem_span_singleton.mpr hd))
            (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hb))
      let eQ := (Ideal.quotientEquivAlgOfEq K hkerQ).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := ψQ.rangeRestrict) ψQ.rangeRestrict_surjective)
      have _ : Algebra.FiniteType K ψQ.range :=
        Algebra.FiniteType.of_surjective ψQ.rangeRestrict ψQ.rangeRestrict_surjective
      have htr_le : (Algebra.trdeg K ψQ.range).toNat ≤ (Algebra.trdeg K (C ⧸ Q)).toNat :=
        Cardinal.toNat_le_toNat (_root_.trdeg_le_of_injective ψQ.range.val Subtype.val_injective)
          (_root_.trdeg_lt_aleph0_of_finiteType (R := K) (S := C ⧸ Q))
      have hdim_eq : ringKrullDim ψQ.range = (M : WithBot ℕ∞) := by
        rw [← ringKrullDim_eq_of_ringEquiv eQ.toRingEquiv, hdimQ]
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K ψQ.range] at hdim_eq
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K (C ⧸ Q)] at hdim_lt
      have hM_eq : (Algebra.trdeg K ψQ.range).toNat = M := by exact_mod_cast hdim_eq
      have hlt_nat : (Algebra.trdeg K (C ⧸ Q)).toNat < M := by exact_mod_cast hdim_lt
      omega
    choose bQ hbQ_ndvd hbQ_mem using hexQ; let T := hfin.toFinset
    refine ⟨∏ Q ∈ T.attach, bQ Q.1 (hfin.mem_toFinset.mp Q.2), ?_, fun ψ hψ ↦ ?_⟩
    · intro hdvd
      have haux : ∀ S : Finset {Q // Q ∈ T}, Δ ∣ ∏ Q ∈ S, bQ Q.1 (hfin.mem_toFinset.mp Q.2) →
          False := fun S ↦ by
        induction S using Finset.induction with
        | empty => intro h1; exact hΔ_prime.not_isUnit (isUnit_of_dvd_one h1)
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]; intro hd
          exact (hΔ_prime.dvd_or_dvd hd).elim (hbQ_ndvd a.1 (hfin.mem_toFinset.mp a.2)) ih
      exact haux T.attach hdvd
    · have _ : (RingHom.ker ψ.toRingHom).IsPrime := RingHom.ker_isPrime ψ.toRingHom
      obtain ⟨Q, hQ_min, hQ_le⟩ := Ideal.exists_minimalPrimes_le
        ((Ideal.span_singleton_le_iff_mem (RingHom.ker ψ.toRingHom)).mpr (RingHom.mem_ker.mpr hψ))
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_attach T ⟨Q, hfin.mem_toFinset.mpr hQ_min⟩) ?_
      have hev_eq : eval (fun r ↦ ψ (Φ (X r))) (bQ Q hQ_min) = ψ (Φ (bQ Q hQ_min)) := by
        rw [← aeval_eq_eval, ← AlgHom.comp_apply]
        congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp
      rw [hev_eq]; exact hQ_le (hbQ_mem Q hQ_min)
  · have hle : Ideal.span {Δ} ≤ RingHom.ker Φ.toRingHom :=
      (Ideal.span_singleton_le_iff_mem _).mpr hΔ_ker
    obtain ⟨b, hb_ker, hb_not⟩ : ∃ b, b ∈ RingHom.ker Φ.toRingHom ∧ b ∉ Ideal.span {Δ} := by
      by_contra! hall; exact hker (le_antisymm hall hle)
    refine ⟨b, fun hd ↦ hb_not (Ideal.mem_span_singleton.mpr hd), fun ψ _ ↦ ?_⟩
    have hev_eq : eval (fun r ↦ ψ (Φ (X r))) b = ψ (Φ b) := by
      rw [← aeval_eq_eval, ← AlgHom.comp_apply]
      congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp
    rw [hev_eq, show Φ b = 0 from hb_ker, map_zero]

/-- Splits a sum over a finite index set along an embedding `I_piv` and its complement. -/
theorem sum_piv_add_free {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    {k : ℕ} (I_piv : Fin k ↪ α) (f : α → β) :
    ∑ r : α, f r = (∑ j : Fin k, f (I_piv j)) +
      ∑ a : {r : α // r ∉ Set.range I_piv}, f a.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range I_piv)]
  congr 1
  · exact (Finset.sum_bij (fun j _ ↦ I_piv j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩)
      (fun _ _ _ _ h ↦ I_piv.injective h)
      (fun r hr ↦ let ⟨j, hj⟩ := (Finset.mem_filter.mp hr).2; ⟨j, Finset.mem_univ j, hj⟩)
      fun _ _ ↦ rfl).symm
  · exact (Finset.sum_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl).symm

/-- Krull dimension of a smooth `K`-algebra of relative dimension `d` is `d`. -/
theorem ringKrullDim_of_smoothOfRelativeDimension {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {d : ℕ} [Algebra.SmoothOfRelativeDimension d K A] [Nontrivial A] :
    ringKrullDim A = (d : WithBot ℕ∞) := by
  have _ := specSmoothOfAlg (R := K) (S := A) d
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := d)
    (Spec.map (ofHom (algebraMap K A)))

/-- Krull dimension of the conormal polynomial bundle `MvPolynomial I_free A'` over a `d`-dim
finite-type `K`-algebra `A'` is `M`. -/
theorem ringKrullDim_mvPolynomial_free_pivots {K A' : Type} [Field K] [CommRing A'] [Algebra K A']
    [Algebra.FiniteType K A'] {d M : ℕ} (hdM : d ≤ M) (hdimA' : ringKrullDim A' = (d : WithBot ℕ∞))
    (I_piv : Fin (d + 1) ↪ Fin (M + 1)) :
    ringKrullDim (MvPolynomial {r : Fin (M + 1) // r ∉ Set.range I_piv} A') = (M : WithBot ℕ∞) := by
  classical
  have _ : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have hcard_free : Fintype.card {r : Fin (M + 1) // r ∉ Set.range I_piv} = M - d := by
    have h1 := Fintype.card_subtype_compl (· ∈ Set.range I_piv)
    have h2 : Fintype.card {r : Fin (M + 1) // r ∈ Set.range I_piv} = d + 1 := by
      rw [Fintype.card_congr (Equiv.ofInjective I_piv I_piv.injective).symm, Fintype.card_fin]
    rw [Fintype.card_fin] at h1; change Fintype.card {r // r ∉ Set.range I_piv} = M - d; omega
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, hdimA', Nat.card_eq_fintype_card,
    hcard_free]; norm_cast; omega

private lemma algebraicIndependent_of_etale_away {K C ι : Type*} [Field K] [CommRing C]
    [IsDomain C] [Algebra K C] (g : ι → C) {d_jac : C} (hd : d_jac ≠ 0)
    (het : (MvPolynomial.aeval (R := K)
      fun i ↦ algebraMap C (Localization.Away d_jac) (g i)).toRingHom.Etale) :
    AlgebraicIndependent K g := by
  let L := Localization.Away d_jac
  let _ : Algebra (MvPolynomial ι K) L :=
    (MvPolynomial.aeval (R := K) fun i ↦ algebraMap C L (g i)).toRingHom.toAlgebra
  have _ : Algebra.Etale (MvPolynomial ι K) L := RingHom.etale_algebraMap.mp het
  have _ : Module.Flat (MvPolynomial ι K) L := inferInstance
  have _ : IsDomain L :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  rw [algebraicIndependent_iff_injective_aeval]; intro p₁ p₂ hp
  have hL : algebraMap (MvPolynomial ι K) L (p₁ - p₂) = 0 := by
    change aeval (fun i ↦ algebraMap C L (g i)) (p₁ - p₂) = 0
    rw [show (aeval (R := K) fun i ↦ algebraMap C L (g i)) =
      (IsScalarTower.toAlgHom K C L).comp (aeval (R := K) g) from
        MvPolynomial.algHom_ext fun i ↦ by simp, AlgHom.comp_apply, map_sub, hp, sub_self, map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rwa [Algebra.smul_def, mul_one] :
    (p₁ - p₂) • (1 : L) = 0)).resolve_right one_ne_zero)

/-- Étale Kähler basis `b_C : Module.Basis (I_free ⊕ Fin d) C Ω[C⁄K]` on the polynomial bundle
`C = MvPolynomial I_free (Localization.Away g)` over a smooth étale-framed `K`-algebra `A`. -/
theorem conormal_bundle_derivations {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {d : ℕ} {I_free : Type}
    [DecidableEq I_free] (t : Fin d → A) (b_A : Module.Basis (Fin d) A Ω[A⁄K])
    (hb_A : ∀ u, b_A u = KaehlerDifferential.D K A (t u))
    (ht_et : (MvPolynomial.aeval (R := K) t).toRingHom.Etale) (g : A) :
    let A' := Localization.Away g
    let C := MvPolynomial I_free A'
    let b' := TauCeti.kaehlerBasisOfFormallyEtale K A A' b_A
    let D' : Fin d → Derivation K A' A' := fun u ↦ (b'.coord u).compDer (KaehlerDifferential.D K A')
    ∃ b_C : Module.Basis (I_free ⊕ Fin d) C Ω[C⁄K],
      let D_C (idx : I_free ⊕ Fin d) : Derivation K C C :=
        (b_C.coord idx).compDer (KaehlerDifferential.D K C)
      (∀ idx (a : I_free), D_C idx (X a) = if idx = Sum.inl a then 1 else 0) ∧
      (∀ (a : I_free) x, D_C (Sum.inl a) (MvPolynomial.C x) = 0) ∧
      (∀ u x, D_C (Sum.inr u) (MvPolynomial.C x) = MvPolynomial.C (D' u x)) := by
  classical
  intro A' C b' D'
  let D : Fin d → Derivation K A A := fun u ↦ (b_A.coord u).compDer (KaehlerDifferential.D K A)
  let t' (u : Fin d) : A' := algebraMap A A' (t u)
  let _ : Algebra (MvPolynomial (Fin d) K) A := (aeval (R := K) t).toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin d) K) A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (aeval_C t r).symm
  have _ : Algebra.Etale (MvPolynomial (Fin d) K) A := RingHom.etale_algebraMap.mp ht_et
  have _ : Algebra.Etale A A' := Algebra.Etale.of_isLocalizationAway g
  have _ : IsScalarTower K (MvPolynomial (Fin d) K) A' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K A A',
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d) K) A,
      IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) K) A A']
  have _ : Algebra.Etale (MvPolynomial (Fin d) K) A' :=
    Algebra.Etale.comp (MvPolynomial (Fin d) K) A A'
  have hD'_alg (u : Fin d) (a : A) : D' u (algebraMap A A' a) = algebraMap A A' (D u a) := by
    change b'.repr (KaehlerDifferential.D K A' (algebraMap A A' a)) u = _
    rw [← KaehlerDifferential.map_D K K A A', TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl
  let P₀ := MvPolynomial (Fin d) K; let P_tot := MvPolynomial (I_free ⊕ Fin d) K
  let e_sum : P_tot ≃ₐ[K] MvPolynomial I_free P₀ := MvPolynomial.sumAlgEquiv K I_free (Fin d)
  let _ : Algebra (MvPolynomial I_free P₀) C := (MvPolynomial.map (algebraMap P₀ A')).toAlgebra
  have _ : IsScalarTower P₀ (MvPolynomial I_free P₀) C :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (MvPolynomial.map_C (algebraMap P₀ A') p).symm
  have _ : Algebra.FormallyEtale (MvPolynomial I_free P₀) C :=
    Algebra.FormallyEtale.of_equiv (A := MvPolynomial I_free P₀ ⊗[P₀] A')
      { (Algebra.TensorProduct.comm P₀ (MvPolynomial I_free P₀) A').toRingEquiv.trans
          (MvPolynomial.algebraTensorAlgEquiv P₀ A').toRingEquiv with
        commutes' := fun p ↦ by
          change MvPolynomial.algebraTensorAlgEquiv P₀ A' (1 ⊗ₜ p) = _
          rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]; rfl }
  let _ : Algebra P_tot (MvPolynomial I_free P₀) := e_sum.toRingHom.toAlgebra
  let _ : Algebra P_tot C :=
    ((algebraMap (MvPolynomial I_free P₀) C).comp e_sum.toRingHom).toAlgebra
  have _ : IsScalarTower P_tot (MvPolynomial I_free P₀) C :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K P_tot C := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change MvPolynomial.C (algebraMap K A' c) =
      MvPolynomial.map (algebraMap P₀ A') (e_sum (MvPolynomial.C c))
    rw [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C <|
      (IsScalarTower.algebraMap_apply K P₀ A' c).trans (by rw [MvPolynomial.algebraMap_eq])
  have _ : Algebra.FormallyEtale P_tot (MvPolynomial I_free P₀) :=
    RingHom.formallyEtale_algebraMap.mp (RingHom.Etale.of_bijective e_sum.bijective).formallyEtale
  have _ : Algebra.FormallyEtale P_tot C :=
    Algebra.FormallyEtale.comp P_tot (MvPolynomial I_free P₀) C
  let b_C : Module.Basis (I_free ⊕ Fin d) C Ω[C⁄K] :=
    TauCeti.kaehlerBasisOfFormallyEtale K P_tot C (KaehlerDifferential.mvPolynomialBasis K _)
  let D_C (idx : I_free ⊕ Fin d) : Derivation K C C :=
    (b_C.coord idx).compDer (KaehlerDifferential.D K C)
  have hDC_X (idx : I_free ⊕ Fin d) (a : I_free) :
      D_C idx (X a) = if idx = Sum.inl a then 1 else 0 := by
    have hX : algebraMap P_tot C (X (Sum.inl a)) = X a := by
      change MvPolynomial.map (algebraMap P₀ A') (e_sum (X (Sum.inl a))) = X a
      rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
    change b_C.repr (KaehlerDifferential.D K C (X a)) idx = _
    rw [← hX, ← KaehlerDifferential.map_D K K P_tot C,
      ← KaehlerDifferential.mvPolynomialBasis_apply K (I_free ⊕ Fin d) (Sum.inl a),
      ← TauCeti.kaehlerBasisOfFormallyEtale_apply K P_tot C, b_C.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hDC_t (idx : I_free ⊕ Fin d) (u : Fin d) :
      D_C idx (MvPolynomial.C (t' u)) = if idx = Sum.inr u then 1 else 0 := by
    have ht : algebraMap P_tot C (X (Sum.inr u)) = MvPolynomial.C (t' u) := by
      change MvPolynomial.map (algebraMap P₀ A') (e_sum (X (Sum.inr u))) = MvPolynomial.C (t' u)
      rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]
      congr 1; exact (IsScalarTower.algebraMap_apply P₀ A A' (X u)).trans
        (congrArg (algebraMap A A') (aeval_X t u))
    change b_C.repr (KaehlerDifferential.D K C (MvPolynomial.C (t' u))) idx = _
    rw [← ht, ← KaehlerDifferential.map_D K K P_tot C,
      ← KaehlerDifferential.mvPolynomialBasis_apply K (I_free ⊕ Fin d) (Sum.inr u),
      ← TauCeti.kaehlerBasisOfFormallyEtale_apply K P_tot C, b_C.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  let compC (idx : I_free ⊕ Fin d) : Derivation K A' C :=
    { toFun := fun y ↦ D_C idx (MvPolynomial.C y)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun c y ↦ by
        rw [Algebra.smul_def, map_mul, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K A' C, ← Algebra.smul_def, Derivation.map_smul,
          RingHom.id_apply]
      leibniz' := fun y z ↦ by
        change D_C idx (MvPolynomial.C (y * z)) =
          y • D_C idx (MvPolynomial.C z) + z • D_C idx (MvPolynomial.C y)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      map_one_eq_zero' := by
        change D_C idx (MvPolynomial.C 1) = 0; rw [map_one, Derivation.map_one_eq_zero] }
  refine ⟨b_C, hDC_X, fun a x ↦ ?_, fun u x ↦ ?_⟩
  · have hδ0 : (compC (Sum.inl a)).liftKaehlerDifferential = 0 := b'.ext fun u ↦ by
      rw [show b' u = KaehlerDifferential.D K A' (t' u) by simp [b', hb_A u, t'],
        Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      change D_C (Sum.inl a) (MvPolynomial.C (t' u)) = 0; rw [hDC_t]; simp
    have h := congrArg (fun f : Ω[A'⁄K] →ₗ[A'] C ↦ f (KaehlerDifferential.D K A' x)) hδ0
    rwa [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
  · let δ₂ : Derivation K A' C :=
      { toFun := fun y ↦ MvPolynomial.C (D' u y)
        map_add' := fun _ _ ↦ by rw [map_add, map_add]
        map_smul' := fun c y ↦ by
          rw [Derivation.map_smul, Algebra.smul_def, map_mul, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply K A' C, ← Algebra.smul_def, RingHom.id_apply]
        leibniz' := fun y z ↦ by
          change MvPolynomial.C (D' u (y * z)) =
            y • MvPolynomial.C (D' u z) + z • MvPolynomial.C (D' u y)
          rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        map_one_eq_zero' := by
          change MvPolynomial.C (D' u 1) = 0; rw [Derivation.map_one_eq_zero, map_zero] }
    have heq : (compC (Sum.inr u)).liftKaehlerDifferential = δ₂.liftKaehlerDifferential :=
      b'.ext fun w ↦ by
        rw [show b' w = KaehlerDifferential.D K A' (t' w) by simp [b', hb_A w, t'],
          Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
        change D_C (Sum.inr u) (MvPolynomial.C (t' w)) = MvPolynomial.C (D' u (t' w))
        rw [hDC_t, hD'_alg, (dual_derivations_comm t b_A hb_A).1 u w]; split_ifs <;> simp_all
    have h := congrArg (fun f : Ω[A'⁄K] →ₗ[A'] C ↦ f (KaehlerDifferential.D K A' x)) heq
    rwa [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D] at h

/-- Universal polynomial-bundle conormal coordinate map `Φ : K[H] →ₐ[K] A'[X_{I_free}]` solving
the linear tangency system along an invertible `(d + 1) × (d + 1)` pivot minor `P'`. -/
theorem conormal_bundle_poly_map {K A' : Type} [Field K] [CommRing A'] [Algebra K A'] {d M : ℕ}
    (I_piv : Fin (d + 1) ↪ Fin (M + 1)) (v' : Fin (M + 1) → A') (D' : Fin d → Derivation K A' A')
    (hP'_u : IsUnit (Matrix.of fun (row col : Fin (d + 1)) ↦
      Fin.cases (motive := fun _ ↦ A') (v' (I_piv col)) (fun u ↦ D' u (v' (I_piv col))) row).det) :
    let I_free := {r : Fin (M + 1) // r ∉ Set.range I_piv}; let C := MvPolynomial I_free A'
    let P' : Matrix (Fin (d + 1)) (Fin (d + 1)) A' := Matrix.of fun row col ↦
      Fin.cases (motive := fun _ ↦ A') (v' (I_piv col)) (fun u ↦ D' u (v' (I_piv col))) row
    let R' : Matrix (Fin (d + 1)) I_free A' := Matrix.of fun row a ↦
      Fin.cases (motive := fun _ ↦ A') (v' a.1) (fun u ↦ D' u (v' a.1)) row
    let Q' : Matrix (Fin (d + 1)) I_free A' := P'⁻¹ * R'
    ∃ Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C,
      P' * Q' = R' ∧
      (∀ j, Φ (X (I_piv j)) = -∑ a : I_free, MvPolynomial.C (Q' j a) * X a) ∧
      (∀ a : I_free, Φ (X a.1) = X a) ∧
      (∀ row, ∑ r, Φ (X r) * MvPolynomial.C
        (Fin.cases (motive := fun _ ↦ A') (v' r) (fun u ↦ D' u (v' r)) row) = 0) ∧
      (∀ (ev : A' →ₐ[K] K) (H : Fin (M + 1) → K),
        ev (∑ r, H r • v' r) = 0 → (∀ u, ev (D' u (∑ r, H r • v' r)) = 0) →
        ∃ ψ : C →ₐ[K] K, (∀ a : A', ψ (MvPolynomial.C a) = ev a) ∧
          (∀ r, ψ (Φ (X r)) = H r)) := by
  classical
  intro I_free C P' R' Q'
  have hPQ : P' * Q' = R' := by
    dsimp only [Q']; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P' hP'_u, Matrix.one_mul]
  let h_coord (r : Fin (M + 1)) : C :=
    if hr : r ∈ Set.range I_piv then -∑ a : I_free, MvPolynomial.C (Q' hr.choose a) * X a
    else X ⟨r, hr⟩
  let Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C := aeval h_coord
  have hΦ_piv (j : Fin (d + 1)) :
      Φ (X (I_piv j)) = -∑ a : I_free, MvPolynomial.C (Q' j a) * X a := by
    have hj : I_piv j ∈ Set.range I_piv := ⟨j, rfl⟩
    dsimp only [Φ, h_coord]; rw [aeval_X, dite_eq_left hj, I_piv.injective hj.choose_spec]
  have hΦ_free (a : I_free) : Φ (X a.1) = X a := by
    dsimp only [Φ, h_coord]; rw [aeval_X, dite_eq_right a.2]
  refine ⟨Φ, hPQ, hΦ_piv, hΦ_free, fun row ↦ ?_, fun ev H h0 h1 ↦ ?_⟩
  · rw [sum_piv_add_free I_piv]
    simp_rw [hΦ_piv, hΦ_free, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum : ∑ a : I_free, ∑ j : Fin (d + 1),
        MvPolynomial.C (Q' j a) * X a * MvPolynomial.C (P' row j) =
        ∑ a : I_free, X a * MvPolynomial.C (R' row a) := Finset.sum_congr rfl fun a _ ↦ by
      have hPQ_ra := congrFun (congrFun hPQ row) a
      rw [Matrix.mul_apply] at hPQ_ra; rw [← hPQ_ra, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
    exact (congrArg (fun x ↦ -x + _) hsum).trans (neg_add_cancel _)
  · let ψ : C →ₐ[K] K :=
      { eval₂Hom ev.toRingHom (fun a : I_free ↦ H a.1) with
        commutes' := fun c ↦ by
          change eval₂Hom ev.toRingHom _ (MvPolynomial.C (algebraMap K A' c)) = c
          rw [eval₂Hom_C]; exact ev.commutes c }
    have hψC (a : A') : ψ (MvPolynomial.C a) = ev a := eval₂Hom_C _ _ a
    have hψX (a : I_free) : ψ (X a) = H a.1 := eval₂Hom_X' _ _ a
    refine ⟨ψ, hψC, fun r ↦ ?_⟩
    by_cases hr : r ∈ Set.range I_piv
    · obtain ⟨j, rfl⟩ := hr
      have hsys : (P'.map ev).mulVec (fun k ↦ H (I_piv k)) =
          -(R'.map ev).mulVec (fun a ↦ H a.1) := by
        ext row
        have hlin : ∑ s : Fin (M + 1), H s * ev (Fin.cases (motive := fun _ ↦ A')
            (v' s) (fun u ↦ D' u (v' s)) row) = 0 := by
          refine Fin.cases ?_ (fun u ↦ ?_) row
          · rw [map_sum] at h0; refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h0
            rw [map_smul, smul_eq_mul]; rfl
          · have h1u := h1 u; rw [map_sum, map_sum] at h1u
            refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h1u
            rw [Derivation.map_smul, map_smul, smul_eq_mul]; rfl
        rw [sum_piv_add_free I_piv] at hlin
        have hL : ∑ k : Fin (d + 1), H (I_piv k) * ev (Fin.cases (motive := fun _ ↦ A')
            (v' (I_piv k)) (fun u ↦ D' u (v' (I_piv k))) row) =
            (P'.map ev).mulVec (fun k ↦ H (I_piv k)) row :=
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]; rfl
        have hR : ∑ a : I_free, H a.1 * ev (Fin.cases (motive := fun _ ↦ A')
            (v' a.1) (fun u ↦ D' u (v' a.1)) row) =
            (R'.map ev).mulVec (fun a ↦ H a.1) row :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]; rfl
        rw [hL, hR] at hlin; exact eq_neg_of_add_eq_zero_left hlin
      have hsol := congrArg ((P'⁻¹.map ev).mulVec ·) hsys
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul P' hP'_u,
        Matrix.map_one ev (map_zero ev) (map_one ev), Matrix.one_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, ← Matrix.map_mul] at hsol
      have hj := congrFun hsol j
      rw [hΦ_piv, map_neg, map_sum, hj, Pi.neg_apply]; congr 1
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, hψC, hψX]; rfl
    · rw [hΦ_free ⟨r, hr⟩, hψX]

private abbrev conormalPivotMat {K A' : Type} [Field K] [CommRing A'] [Algebra K A'] {d M : ℕ}
    (I_piv : Fin (d + 1) ↪ Fin (M + 1)) (v' : Fin (M + 1) → A') (D' : Fin d → Derivation K A' A') :
    Matrix (Fin (d + 1)) (Fin (d + 1)) A' :=
  Matrix.of fun row col ↦
    Fin.cases (motive := fun _ ↦ A') (v' (I_piv col)) (fun u ↦ D' u (v' (I_piv col))) row

private abbrev conormalFreeMat {K A' : Type} [Field K] [CommRing A'] [Algebra K A'] {d M : ℕ}
    (I_piv : Fin (d + 1) ↪ Fin (M + 1)) (v' : Fin (M + 1) → A') (D' : Fin d → Derivation K A' A') :
    Matrix (Fin (d + 1)) {r : Fin (M + 1) // r ∉ Set.range I_piv} A' :=
  Matrix.of fun row a ↦ Fin.cases (motive := fun _ ↦ A') (v' a.1) (fun u ↦ D' u (v' a.1)) row

private lemma conormal_etale_frame_and_algIndep {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {d M : ℕ} [Algebra.SmoothOfRelativeDimension d K A]
    (ev₀ : A →ₐ[K] K) (t : Fin d → A) (b_A : Module.Basis (Fin d) A Ω[A⁄K])
    (hb_A : ∀ u, b_A u = KaehlerDifferential.D K A (t u))
    (ht_et : (MvPolynomial.aeval (R := K) t).toRingHom.Etale)
    (v : Fin (M + 1) → A) (I_piv : Fin (d + 1) ↪ Fin (M + 1)) (H₀ : Fin (M + 1) → K)
    (hP_det : (Matrix.of fun (row col : Fin (d + 1)) ↦
      Fin.cases (motive := fun _ ↦ K) (ev₀ (v (I_piv col)))
        (fun u ↦ ev₀ (((b_A.coord u).compDer (KaehlerDifferential.D K A)) (v (I_piv col))))
        row).det ≠ 0)
    (hf₀_0 : ev₀ (∑ r, H₀ r • v r) = 0)
    (hDf₀_0 : ∀ u : Fin d,
      ev₀ (((b_A.coord u).compDer (KaehlerDifferential.D K A)) (∑ r, H₀ r • v r)) = 0)
    (hHess_det : (Matrix.of fun u w : Fin d ↦
      ev₀ (((b_A.coord u).compDer (KaehlerDifferential.D K A))
        (((b_A.coord w).compDer (KaehlerDifferential.D K A)) (∑ r, H₀ r • v r)))).det ≠ 0) :
    let D : Fin d → Derivation K A A := fun u ↦ (b_A.coord u).compDer (KaehlerDifferential.D K A)
    let P_mat := conormalPivotMat I_piv v D; let A' := Localization.Away P_mat.det
    let I_free := {r : Fin (M + 1) // r ∉ Set.range I_piv}; let C := MvPolynomial I_free A'
    let b' := TauCeti.kaehlerBasisOfFormallyEtale K A A' b_A
    let D' : Fin d → Derivation K A' A' := fun u ↦ (b'.coord u).compDer (KaehlerDifferential.D K A')
    let v' : Fin (M + 1) → A' := fun r ↦ algebraMap A A' (v r)
    let P' := conormalPivotMat I_piv v' D'; let R' := conormalFreeMat I_piv v' D'
    let Q' : Matrix (Fin (d + 1)) I_free A' := P'⁻¹ * R'
    ∃ (Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C)
      (D_C : I_free ⊕ Fin d → Derivation K C C) (e_piv : Fin d → Fin (d + 1)),
      P_mat.det ≠ 0 ∧ IsUnit P'.det ∧ P' * Q' = R' ∧
      (∀ u a, D' u (algebraMap A A' a) = algebraMap A A' (D u a)) ∧
      (∀ j, Φ (X (I_piv j)) = -∑ a : I_free, MvPolynomial.C (Q' j a) * X a) ∧
      (∀ a : I_free, Φ (X a.1) = X a) ∧
      (∀ row, ∑ r, Φ (X r) * MvPolynomial.C
        (Fin.cases (motive := fun _ ↦ A') (v' r) (fun u ↦ D' u (v' r)) row) = 0) ∧
      (∀ idx (a : I_free), D_C idx (X a) = if idx = Sum.inl a then 1 else 0) ∧
      (∀ (a : I_free) x, D_C (Sum.inl a) (MvPolynomial.C x) = 0) ∧
      (∀ u x, D_C (Sum.inr u) (MvPolynomial.C x) = MvPolynomial.C (D' u x)) ∧
      (∀ u, ∑ j, MvPolynomial.C (P' 0 j) * D_C (Sum.inr u) (Φ (X (I_piv j))) = 0) ∧
      (∀ w u, ∑ j, MvPolynomial.C (P' w.succ j) * D_C (Sum.inr u) (Φ (X (I_piv j))) =
        -(∑ r, Φ (X r) * MvPolynomial.C (D' u (D' w (v' r))))) ∧
      (Matrix.of fun w u : Fin d ↦
        ∑ r, Φ (X r) * MvPolynomial.C (D' u (D' w (v' r)))).det ≠ 0 ∧
      AlgebraicIndependent K (fun idx : I_free ⊕ Fin d ↦
        Sum.elim (fun a ↦ Φ (X a.1)) (fun k ↦ Φ (X (I_piv (e_piv k)))) idx) ∧
      (∀ (ev : A' →ₐ[K] K) (H : Fin (M + 1) → K),
        ev (algebraMap A A' (∑ r, H r • v r)) = 0 →
        (∀ u, ev (algebraMap A A' (D u (∑ r, H r • v r))) = 0) →
        ∃ ψ : C →ₐ[K] K, (∀ a : A', ψ (MvPolynomial.C a) = ev a) ∧
          (∀ r, ψ (Φ (X r)) = H r)) := by
  classical
  intro D P_mat A' I_free C b' D' v' P' R' Q'
  have hP_ev : P_mat.map ev₀.toRingHom = Matrix.of fun (row col : Fin (d + 1)) ↦
      Fin.cases (motive := fun _ ↦ K) (ev₀ (v (I_piv col)))
        (fun u ↦ ev₀ (D u (v (I_piv col)))) row := by ext row col; cases row using Fin.cases <;> rfl
  have hP_ev_det : ev₀ P_mat.det ≠ 0 := by
    change ev₀.toRingHom P_mat.det ≠ 0; rw [RingHom.map_det, RingHom.mapMatrix_apply, hP_ev]
    exact hP_det
  have hP_ne0 : P_mat.det ≠ 0 := fun h0 ↦ hP_ev_det (by rw [h0, map_zero])
  have _ : IsDomain A' :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hP_ne0)
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  have _ : Algebra.Smooth K A' := Algebra.Smooth.comp K A A'
  have _ : Algebra.Smooth K C := Algebra.Smooth.comp K A' C
  have hP_ev_u : IsUnit (ev₀.toRingHom P_mat.det) := isUnit_iff_ne_zero.mpr hP_ev_det
  let ev₀' : A' →ₐ[K] K := { IsLocalization.Away.lift P_mat.det hP_ev_u with
    commutes' := fun c ↦ (IsLocalization.Away.lift_eq P_mat.det hP_ev_u _).trans (ev₀.commutes c) }
  have hev₀'_alg (a : A) : ev₀' (algebraMap A A' a) = ev₀ a :=
    IsLocalization.Away.lift_eq P_mat.det hP_ev_u a
  have hD'_alg (u : Fin d) (a : A) : D' u (algebraMap A A' a) = algebraMap A A' (D u a) := by
    change b'.repr (KaehlerDifferential.D K A' (algebraMap A A' a)) u = _
    rw [← KaehlerDifferential.map_D K K A A', TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl
  have hP'_eq : P' = P_mat.map (algebraMap A A') := by
    ext row col; refine Fin.cases ?_ (fun u ↦ ?_) row <;> simp [P', P_mat, v', hD'_alg]
  have hP'_u : IsUnit P'.det := by
    rw [hP'_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit P_mat.det
  obtain ⟨Φ, hPQ, hΦ_piv, hΦ_free, hvan_row, hKpt'⟩ := conormal_bundle_poly_map I_piv v' D' hP'_u
  have hKpt (ev : A' →ₐ[K] K) (H : Fin (M + 1) → K)
      (h0 : ev (algebraMap A A' (∑ r, H r • v r)) = 0)
      (h1 : ∀ u, ev (algebraMap A A' (D u (∑ r, H r • v r))) = 0) :
      ∃ ψ : C →ₐ[K] K, (∀ a : A', ψ (MvPolynomial.C a) = ev a) ∧ (∀ r, ψ (Φ (X r)) = H r) :=
    hKpt' ev H (by
      rw [show (∑ r, H r • v' r) = algebraMap A A' (∑ r, H r • v r) by
        rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦
          (map_smul (IsScalarTower.toAlgHom K A A') (H r) (v r)).symm]; exact h0)
      (fun u ↦ by
        rw [show D' u (∑ r, H r • v' r) = algebraMap A A' (D u (∑ r, H r • v r)) by
          rw [map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Derivation.map_smul, Derivation.map_smul, hD'_alg]
            exact (map_smul (IsScalarTower.toAlgHom K A A') (H r) (D u (v r))).symm]
        exact h1 u)
  obtain ⟨b_C, hDC_X, hDC_inl_C, hDC_inr_C⟩ :=
    conormal_bundle_derivations (I_free := I_free) t b_A hb_A ht_et P_mat.det
  let D_C (idx : I_free ⊕ Fin d) : Derivation K C C :=
    (b_C.coord idx).compDer (KaehlerDifferential.D K C)
  let J_piv : Matrix (Fin (d + 1)) (Fin d) C :=
    Matrix.of fun j u ↦ D_C (Sum.inr u) (Φ (X (I_piv j)))
  let Hess_C : Matrix (Fin d) (Fin d) C :=
    Matrix.of fun w u ↦ ∑ r : Fin (M + 1), Φ (X r) * MvPolynomial.C (D' u (D' w (v' r)))
  have hPJ_row (u : Fin d) (f : Fin (M + 1) → A')
      (h0 : D_C (Sum.inr u) (∑ r, Φ (X r) * MvPolynomial.C (f r)) = 0) :
      (∑ j : Fin (d + 1), MvPolynomial.C (f (I_piv j)) * J_piv j u) +
        ∑ r, Φ (X r) * MvPolynomial.C (D' u (f r)) = 0 := by
    rw [map_sum, show (∑ r, D_C (Sum.inr u) (Φ (X r) * MvPolynomial.C (f r))) =
        (∑ r, D_C (Sum.inr u) (Φ (X r)) * MvPolynomial.C (f r)) +
        ∑ r, Φ (X r) * MvPolynomial.C (D' u (f r)) from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Derivation.leibniz, hDC_inr_C, smul_eq_mul, smul_eq_mul]; ring,
      sum_piv_add_free I_piv] at h0
    rw [show (∑ a : I_free, D_C (Sum.inr u) (Φ (X a.1)) * MvPolynomial.C (f a.1)) = 0 from
      Finset.sum_eq_zero fun a _ ↦ by rw [hΦ_free a, hDC_X]; simp, add_zero] at h0
    rwa [show ∑ j : Fin (d + 1), MvPolynomial.C (f (I_piv j)) * J_piv j u =
      ∑ j : Fin (d + 1), D_C (Sum.inr u) (Φ (X (I_piv j))) * MvPolynomial.C (f (I_piv j)) from
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl]
  have hPJ_0 (u : Fin d) : ∑ j : Fin (d + 1), MvPolynomial.C (P' 0 j) * J_piv j u = 0 := by
    have h := hPJ_row u v' (by simpa using congrArg (D_C (Sum.inr u)) (hvan_row 0))
    rwa [show (∑ r, Φ (X r) * MvPolynomial.C (D' u (v' r))) = 0 from hvan_row u.succ, add_zero] at h
  have hPJ_succ (w u : Fin d) :
      ∑ j : Fin (d + 1), MvPolynomial.C (P' w.succ j) * J_piv j u = -Hess_C w u :=
    eq_neg_of_add_eq_zero_left <| hPJ_row u (fun r ↦ D' w (v' r)) <| by
      simpa using congrArg (D_C (Sum.inr u)) (hvan_row w.succ)
  obtain ⟨ψ₀, hψ₀C, hψ₀Φ⟩ := hKpt ev₀' H₀ (by rw [hev₀'_alg]; exact hf₀_0)
    (fun u ↦ by rw [hev₀'_alg]; exact hDf₀_0 u)
  have hHess_ψ₀ : (Hess_C.map ψ₀).det ≠ 0 := by
    have heq : Hess_C.map ψ₀ = (Matrix.of fun u w : Fin d ↦
        ev₀ (D u (D w (∑ r, H₀ r • v r))))ᵀ := by
      ext w u; simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, Hess_C,
        map_sum, map_mul, hψ₀Φ, hψ₀C, v', hD'_alg, hev₀'_alg]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Derivation.map_smul, Derivation.map_smul, map_smul, smul_eq_mul]
    rw [heq, Matrix.det_transpose]; exact hHess_det
  have hHess_det_ne : Hess_C.det ≠ 0 := fun h0 ↦ hHess_ψ₀ <| by
    have := congrArg ψ₀.toRingHom h0; rwa [map_zero, RingHom.map_det] at this
  have hJpiv_li : LinearIndependent K (J_piv.map ψ₀).col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hJc : (J_piv.map ψ₀).mulVec c = 0 := funext fun j ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc j
    have hmul : ((P'.map ev₀') * (J_piv.map ψ₀)).mulVec c = 0 := by
      rw [← Matrix.mulVec_mulVec, hJc, Matrix.mulVec_zero]
    have hHc : (Hess_C.map ψ₀).mulVec c = 0 := by
      ext w; have hw := congrFun hmul w.succ
      have hPJs : ((P'.map ev₀') * (J_piv.map ψ₀)) w.succ = fun u ↦ -(Hess_C.map ψ₀) w u := by
        ext u; have h := congrArg ψ₀ (hPJ_succ w u)
        simp only [map_sum, map_mul, hψ₀C, map_neg] at h; simpa [Matrix.mul_apply] using h
      simpa [Matrix.mulVec, dotProduct, hPJs] using hw
    exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hHess_ψ₀ hHc) i
  have hJpiv_span : Submodule.span K (Set.range (J_piv.map ψ₀)ᵀ.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [Module.finrank_pi, Fintype.card_fin, Matrix.col_transpose,
        ← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose,
        Matrix.rank_eq_finrank_span_row, Matrix.row_transpose, finrank_span_eq_card hJpiv_li,
        Fintype.card_fin]
  obtain ⟨e_piv, he_det⟩ := exists_submatrix_det_ne_zero_of_span_top (J_piv.map ψ₀)ᵀ hJpiv_span
  let g : I_free ⊕ Fin d → C := fun idx ↦
    Sum.elim (fun a ↦ Φ (X a.1)) (fun k ↦ Φ (X (I_piv (e_piv k)))) idx
  let d_jac : C := b_C.det fun i ↦ KaehlerDifferential.D K C (g i)
  have hdjac_ne : d_jac ≠ 0 := by
    intro h0; apply he_det
    have hM_eq : (b_C.toMatrix (fun i ↦ KaehlerDifferential.D K C (g i))).map ψ₀.toRingHom =
        Matrix.fromBlocks (1 : Matrix I_free I_free K)
          (Matrix.of fun a k ↦ ψ₀ (D_C (Sum.inl a) (Φ (X (I_piv (e_piv k))))))
          (0 : Matrix (Fin d) I_free K) ((J_piv.map ψ₀)ᵀ.submatrix id e_piv) := by
      ext (a | u) (b | k)
      · simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Module.Basis.toMatrix_apply, g, Sum.elim_inl, hΦ_free, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply]
        change ψ₀ (D_C (Sum.inl a) (X b)) = _; rw [hDC_X]
        by_cases hab : a = b <;> simp [hab]
      · rfl
      · simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Module.Basis.toMatrix_apply, g, Sum.elim_inl, hΦ_free, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        change ψ₀ (D_C (Sum.inr u) (X b)) = 0; rw [hDC_X]; simp
      · rfl
    have hdet := congrArg ψ₀.toRingHom h0
    rw [map_zero, show d_jac = (b_C.toMatrix fun i ↦ KaehlerDifferential.D K C (g i)).det from
        Module.Basis.det_apply _ _, RingHom.map_det, RingHom.mapMatrix_apply, hM_eq,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet
    exact hdet
  exact ⟨Φ, D_C, e_piv, hP_ne0, hP'_u, hPQ, hD'_alg, hΦ_piv, hΦ_free, hvan_row, hDC_X, hDC_inl_C,
    hDC_inr_C, hPJ_0, hPJ_succ, hHess_det_ne,
    algebraicIndependent_of_etale_away g hdjac_ne
      (b_C.etale_aeval_localization_away_det g d_jac rfl), hKpt⟩

private lemma conormal_biduality {K A' : Type} [Field K] [CommRing A'] [IsDomain A'] [Algebra K A']
    {d M : ℕ} (I_piv : Fin (d + 1) ↪ Fin (M + 1)) (v' : Fin (M + 1) → A')
    (D' : Fin d → Derivation K A' A') (r₀ : Fin (M + 1)) (hv₀ : v' r₀ = 1)
    (P' : Matrix (Fin (d + 1)) (Fin (d + 1)) A') (hP'_u : IsUnit P'.det)
    (hP'_eq : ∀ row j, P' row j = Fin.cases (motive := fun _ ↦ A') (v' (I_piv j))
      (fun u ↦ D' u (v' (I_piv j))) row)
    (Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K]
      MvPolynomial {r : Fin (M + 1) // r ∉ Set.range I_piv} A')
    (D_C : {r : Fin (M + 1) // r ∉ Set.range I_piv} ⊕ Fin d →
      Derivation K (MvPolynomial {r : Fin (M + 1) // r ∉ Set.range I_piv} A')
        (MvPolynomial {r : Fin (M + 1) // r ∉ Set.range I_piv} A'))
    (R' : Matrix (Fin (d + 1)) {r : Fin (M + 1) // r ∉ Set.range I_piv} A')
    (hR'_eq : ∀ row a, R' row a = Fin.cases (motive := fun _ ↦ A') (v' a.1)
      (fun u ↦ D' u (v' a.1)) row)
    (Q' : Matrix (Fin (d + 1)) {r : Fin (M + 1) // r ∉ Set.range I_piv} A') (hPQ : P' * Q' = R')
    (hΦ_piv : ∀ j, Φ (X (I_piv j)) = -∑ a, MvPolynomial.C (Q' j a) * X a)
    (hΦ_free : ∀ a : {r : Fin (M + 1) // r ∉ Set.range I_piv}, Φ (X a.1) = X a)
    (hDC_X : ∀ idx (a : {r : Fin (M + 1) // r ∉ Set.range I_piv}),
      D_C idx (X a) = if idx = Sum.inl a then 1 else 0)
    (hDC_inl_C : ∀ a x, D_C (Sum.inl a) (MvPolynomial.C x) = 0)
    (hPJ_0 : ∀ u, ∑ j, MvPolynomial.C (P' 0 j) * D_C (Sum.inr u) (Φ (X (I_piv j))) = 0)
    (hPJ_succ : ∀ w u, ∑ j, MvPolynomial.C (P' w.succ j) * D_C (Sum.inr u) (Φ (X (I_piv j))) =
      -(∑ r, Φ (X r) * MvPolynomial.C (D' u (D' w (v' r)))))
    (hHess_det_ne : (Matrix.of fun w u : Fin d ↦
      ∑ r, Φ (X r) * MvPolynomial.C (D' u (D' w (v' r)))).det ≠ 0)
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΦΔ : Φ Δ = 0) :
    ∀ r : Fin (M + 1), Φ (pderiv r Δ) = MvPolynomial.C (v' r) * Φ (pderiv r₀ Δ) := by
  classical
  let I_free := {r : Fin (M + 1) // r ∉ Set.range I_piv}; let C := MvPolynomial I_free A'
  let w_vec (r : Fin (M + 1)) : C := Φ (pderiv r Δ)
  let y_vec : Fin (d + 1) → C := ((P'.map MvPolynomial.C)ᵀ)⁻¹.mulVec (fun j ↦ w_vec (I_piv j))
  have hw_piv : (P'.map MvPolynomial.C)ᵀ.mulVec y_vec = fun j ↦ w_vec (I_piv j) := by
    dsimp only [y_vec]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv]
    · simp
    · rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hP'_u.map MvPolynomial.C
  have hw_rep (j : Fin (d + 1)) : w_vec (I_piv j) =
      ∑ row : Fin (d + 1), MvPolynomial.C (P' row j) * y_vec row := by
    have hj := (congrFun hw_piv j).symm; rw [Matrix.mulVec, dotProduct] at hj; exact hj
  have hw_all (r : Fin (M + 1)) :
      w_vec r = y_vec 0 * MvPolynomial.C (v' r) +
        ∑ u : Fin d, y_vec u.succ * MvPolynomial.C (D' u (v' r)) := by
    by_cases hr : r ∈ Set.range I_piv
    · obtain ⟨j, rfl⟩ := hr; have hj := hw_rep j; rw [Fin.sum_univ_succ] at hj
      rw [hj, hP'_eq 0 j, mul_comm]; congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hP'_eq u.succ j, mul_comm]; rfl
    · let a : I_free := ⟨r, hr⟩; have h0 := congrArg (D_C (Sum.inl a)) hΦΔ
      rw [map_zero, derivation_comp_mvPoly, sum_piv_add_free I_piv] at h0
      have hfree : ∑ b : I_free, w_vec b.1 * D_C (Sum.inl a) (Φ (X b.1)) = w_vec r := by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [hΦ_free b, hDC_X]; simp [Ne.symm hba])
          (fun h ↦ (h (Finset.mem_univ a)).elim), hΦ_free a, hDC_X, ite_eq_left rfl, mul_one]
      have hpiv : ∑ j : Fin (d + 1), w_vec (I_piv j) * D_C (Sum.inl a) (Φ (X (I_piv j))) =
          -∑ j : Fin (d + 1), w_vec (I_piv j) * MvPolynomial.C (Q' j a) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΦ_piv, map_neg, map_sum, mul_neg]; congr 1
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by
            rw [Derivation.leibniz, hDC_inl_C, hDC_X]; simp [Ne.symm hba])
          (fun h ↦ (h (Finset.mem_univ _)).elim), Derivation.leibniz, hDC_inl_C, hDC_X]; simp
      rw [hpiv, hfree] at h0
      rw [show w_vec r = ∑ j : Fin (d + 1), w_vec (I_piv j) * MvPolynomial.C (Q' j a) from
        eq_of_sub_eq_zero (by linear_combination h0)]
      simp_rw [hw_rep, Finset.sum_mul]; rw [Finset.sum_comm]
      have hR : ∑ row : Fin (d + 1), ∑ j : Fin (d + 1),
          MvPolynomial.C (P' row j) * y_vec row * MvPolynomial.C (Q' j a) =
          ∑ row : Fin (d + 1), y_vec row * MvPolynomial.C (R' row a) :=
        Finset.sum_congr rfl fun row _ ↦ by
          have hPQ_ra := congrFun (congrFun hPQ row) a
          rw [Matrix.mul_apply] at hPQ_ra; rw [← hPQ_ra, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      rw [hR, Fin.sum_univ_succ, hR'_eq 0 a]; congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hR'_eq u.succ a]; rfl
  let Hess_C : Matrix (Fin d) (Fin d) C :=
    Matrix.of fun w u ↦ ∑ r : Fin (M + 1), Φ (X r) * MvPolynomial.C (D' u (D' w (v' r)))
  have hy_succ_zero (w : Fin d) : y_vec w.succ = 0 := by
    have hH_mul : (Hess_Cᵀ).mulVec (fun k ↦ y_vec k.succ) = 0 := by
      funext u; have h0 := congrArg (D_C (Sum.inr u)) hΦΔ
      rw [map_zero, derivation_comp_mvPoly, sum_piv_add_free I_piv] at h0
      rw [show (∑ b : I_free, w_vec b.1 * D_C (Sum.inr u) (Φ (X b.1))) = 0 from
        Finset.sum_eq_zero fun b _ ↦ by rw [hΦ_free b, hDC_X]; simp, add_zero] at h0
      change ∑ j : Fin (d + 1), w_vec (I_piv j) * D_C (Sum.inr u) (Φ (X (I_piv j))) = 0 at h0
      simp_rw [hw_rep, Finset.sum_mul] at h0; rw [Finset.sum_comm, Fin.sum_univ_succ] at h0
      have hrow0 : ∑ j,
          MvPolynomial.C (P' 0 j) * y_vec 0 * D_C (Sum.inr u) (Φ (X (I_piv j))) = 0 := by
        rw [show (∑ j, MvPolynomial.C (P' 0 j) * y_vec 0 * D_C (Sum.inr u) (Φ (X (I_piv j)))) =
            y_vec 0 * ∑ j, MvPolynomial.C (P' 0 j) * D_C (Sum.inr u) (Φ (X (I_piv j))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hPJ_0 u, mul_zero]
      have hrows : ∑ k : Fin d, ∑ j : Fin (d + 1),
          MvPolynomial.C (P' k.succ j) * y_vec k.succ * D_C (Sum.inr u) (Φ (X (I_piv j))) =
          -∑ k : Fin d, y_vec k.succ * Hess_C k u := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (∑ j, MvPolynomial.C (P' k.succ j) * y_vec k.succ *
            D_C (Sum.inr u) (Φ (X (I_piv j)))) =
            y_vec k.succ * ∑ j, MvPolynomial.C (P' k.succ j) * D_C (Sum.inr u) (Φ (X (I_piv j))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hPJ_succ k u, mul_neg]
        rfl
      rw [hrow0, zero_add, hrows, neg_eq_zero] at h0
      rw [Matrix.mulVec, dotProduct]
      exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans h0
    have hadj := congrArg (Hess_Cᵀ.adjugate.mulVec ·) hH_mul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.det_transpose] at hadj
    exact (mul_eq_zero.mp (congrFun hadj w)).resolve_left hHess_det_ne
  intro r; have hr := hw_all r; have hr0 := hw_all r₀
  simp only [hy_succ_zero, zero_mul, Finset.sum_const_zero, add_zero] at hr hr0
  rw [hv₀, map_one, mul_one] at hr0
  change w_vec r = MvPolynomial.C (v' r) * w_vec r₀; rw [hr, hr0, mul_comm]

private lemma exists_dominant_avoid_poly {K C : Type} [Field K] [IsAlgClosed K] [CommRing C]
    [IsDomain C] [Algebra K C] [Algebra.FiniteType K C] {M : ℕ}
    (Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C) {Δ : MvPolynomial (Fin (M + 1)) K}
    (hker : RingHom.ker Φ.toRingHom = Ideal.span {Δ}) :
    ∃ B_dom : MvPolynomial (Fin (M + 1)) K, ¬ Δ ∣ B_dom ∧
      ∀ H : Fin (M + 1) → K, eval H Δ = 0 → eval H B_dom ≠ 0 →
        ∃ ψ : C →ₐ[K] K, ∀ r, ψ (Φ (X r)) = H r := by
  let D_q := MvPolynomial (Fin (M + 1)) K ⧸ Ideal.span {Δ}
  have _ : (RingHom.ker Φ.toRingHom).IsPrime := RingHom.ker_isPrime Φ.toRingHom
  have _ : (Ideal.span {Δ}).IsPrime := hker ▸ inferInstance
  have _ : IsDomain D_q := Ideal.Quotient.isDomain (Ideal.span {Δ})
  have _ : Algebra.FiniteType K D_q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing D_q := Algebra.FiniteType.isNoetherianRing K D_q
  let Φ_bar : D_q →ₐ[K] C :=
    Ideal.Quotient.liftₐ (Ideal.span {Δ}) Φ fun _ hp ↦ by rwa [← hker] at hp
  have hΦ_inj : Function.Injective Φ_bar := (RingHom.injective_iff_ker_eq_bot _).mpr <| by
    ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Φ p = 0 ↔ Ideal.Quotient.mk (Ideal.span {Δ}) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]; rfl
  have hft : Φ_bar.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap K D_q) (g := Φ_bar.toRingHom)
      (Φ_bar.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  have hdense : DenseRange (PrimeSpectrum.comap Φ_bar.toRingHom) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot Φ_bar.toRingHom).mp hΦ_inj]; exact bot_le
  have _ : Nonempty (PrimeSpectrum D_q) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  obtain ⟨P₀, hP₀⟩ := ((PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior hdense).nonempty
  obtain ⟨_, ⟨g_bar, rfl⟩, hP₀g, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  obtain ⟨B_dom, rfl⟩ := Ideal.Quotient.mk_surjective g_bar
  refine ⟨B_dom, fun hdvd ↦ hP₀g (by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)]),
    fun H hHΔ hHB ↦ ?_⟩
  let evH : D_q →ₐ[K] K := Ideal.Quotient.liftₐ (Ideal.span {Δ}) (aeval H) fun p hp ↦ by
    obtain ⟨q_p, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hHΔ]
  obtain ⟨P, hP⟩ := interior_subset (hg (show (⟨RingHom.ker evH.toRingHom, RingHom.ker_isPrime _⟩ :
    PrimeSpectrum D_q) ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {Δ}) B_dom) from by
      change aeval H B_dom ≠ 0; rwa [aeval_eq_eval]))
  obtain ⟨ψ, hψ⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker Φ_bar hft evH P hP
  exact ⟨ψ, fun r ↦ by
    have h := DFunLike.congr_fun hψ (Ideal.Quotient.mk (Ideal.span {Δ}) (X r))
    change ψ (Φ (X r)) = aeval H (X r) at h; simpa using h⟩


end ConormalAndBiduality

end PaperLib.AlgebraicGeometry.Cohomology.Etale
