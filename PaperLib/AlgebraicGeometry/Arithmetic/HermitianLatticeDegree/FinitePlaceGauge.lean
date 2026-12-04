/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianOperations
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.RingTheory.DedekindDomain.Factorization
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianDuality

/-!
# Non-Archimedean Lattice Gauges and Dedekind Splitting

This module establishes $\mathcal{O}_K$-lattice quotient splitting for `HermitianLattice K V`
over a number field `K` and constructs the canonical family of non-archimedean $\mathfrak{p}$-adic
lattice norms `finitePlaceNorm E p : V → ℝ` for all `p : HeightOneSpectrum (𝓞 K)`, together with
local-to-global Dedekind reconstruction and fractional-ideal comparison principles.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.memFinFiltration`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.finitePlaceNorm`: the $\mathfrak{p}$-adic
  filtration and canonical ultrametric lattice gauge at `p : HeightOneSpectrum (𝓞 K)`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exists_section_quotient_lattice`: every
  $\mathcal{O}_K$-lattice quotient $0 \to \Lambda_U \to \Lambda \to \Lambda_{V/U} \to 0$ splits.
- Local-to-global Dedekind lattice reconstruction and cofinite integrality (in
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`):
  `mem_lattice_iff_forall_finitePlaceNorm_le_one` and `eventually_finitePlaceNorm_le_one`.
- Comparison and shift principles via $\mathfrak{p}$-adic filtrations (in
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`):
  `finitePlaceNorm_le_of_memFinFiltration_imp`, `finitePlaceNorm_eq_of_memFinFiltration_iff`,
  and `finitePlaceNorm_eq_zpow_mul_of_shift`.
- Localization of fractional ideals at prime powers $\mathfrak{p}^k$:
  `exists_notMem_ideal_mul_fractionalIdeal_le_unitOfPrime_zpow` and
  `exists_notMem_ideal_mul_unitOfPrime_zpow_le_fractionalIdeal`
  (in `PaperLib.AlgebraicGeometry.Hermitian`).

## References

* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain Module NumberField
open scoped nonZeroDivisors Pointwise TensorProduct

namespace PaperLib.AlgebraicGeometry.Hermitian

section SplittingHelpers

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

omit [NumberField K] in
lemma coeToSubmodule_smul_mul (I J : FractionalIdeal (𝓞 K)⁰ K) (L : Submodule (𝓞 K) V) :
    (I * J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • L =
      I.coeToSubmodule • (J.coeToSubmodule • L) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    intro r hr v hv
    have hr' : r ∈ I.coeToSubmodule * J.coeToSubmodule := by
      simpa [FractionalIdeal.coeToSubmodule_mul] using hr
    refine Submodule.mul_induction_on hr' (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [mul_smul]
      exact Submodule.smul_mem_smul ha (Submodule.smul_mem_smul hb hv)
    · rw [add_smul]
      exact Submodule.add_mem _ hx hy
  · rw [Submodule.smul_le]
    intro a ha w hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro b hb v hv
      have hab : a * b ∈ (I * J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
        rw [FractionalIdeal.coeToSubmodule_mul]
        exact Submodule.mul_mem_mul ha hb
      rw [← mul_smul]
      exact Submodule.smul_mem_smul hab hv
    · intro x y hx hy
      rw [smul_add]
      exact Submodule.add_mem _ hx hy

omit [NumberField K] in
lemma coeToSubmodule_smul_one (L : Submodule (𝓞 K) V) :
    (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • L = L := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    intro r hr v hv
    obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = r := by
      simpa [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff] using hr
    rw [← ha, algebraMap_smul]
    exact Submodule.smul_mem _ a hv
  · intro v hv
    have h1 : (1 : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule :=
      FractionalIdeal.one_mem_one (𝓞 K)⁰
    simpa [one_smul] using Submodule.smul_mem_smul h1 hv

omit [NumberField K] in
lemma coeToSubmodule_smul_eq_mul (I J : FractionalIdeal (𝓞 K)⁰ K) :
    I.coeToSubmodule • J.coeToSubmodule = (I * J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
  rw [FractionalIdeal.coeToSubmodule_mul]
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    intro a ha b hb
    exact Submodule.mul_mem_mul ha hb
  · intro x hx
    exact Submodule.mul_induction_on hx
      (fun a ha b hb ↦ Submodule.smul_mem_smul ha hb)
      (fun a b ha hb ↦ Submodule.add_mem _ ha hb)

omit [NumberField K] in
lemma coeToSubmodule_smul_mono_left {I J : FractionalIdeal (𝓞 K)⁰ K} (h : I ≤ J)
    (L : Submodule (𝓞 K) V) :
    I.coeToSubmodule • L ≤ J.coeToSubmodule • L := by
  rw [Submodule.smul_le]
  intro r hr v hv
  exact Submodule.smul_mem_smul (h hr) hv

omit [NumberField K] in
lemma coeToSubmodule_smul_mono_right (I : FractionalIdeal (𝓞 K)⁰ K)
    {L₁ L₂ : Submodule (𝓞 K) V} (h : L₁ ≤ L₂) :
    I.coeToSubmodule • L₁ ≤ I.coeToSubmodule • L₂ := by
  rw [Submodule.smul_le]
  intro r hr v hv
  exact Submodule.smul_mem_smul hr (h hv)

omit [Module K V] [IsScalarTower (𝓞 K) K V] in
private lemma exists_splitting_onto_rank_one {L : Submodule (𝓞 K) V} {W : Type*}
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (hW : Module.finrank K W = 1) (M : Submodule (𝓞 K) W) (hM : M.IsFullLattice K)
    (f : L →ₗ[𝓞 K] M) (hf : Function.Surjective f) :
    ∃ s : M →ₗ[𝓞 K] L, ∀ m : M, f (s m) = m := by
  classical
  have : FiniteDimensional K W := Module.Finite.of_isFullLattice M
  have hWn : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hspanW : K ∙ w₀ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hW, finrank_span_singleton hw₀]
  have hcoord : ∀ w : W, ∃ c : K, c • w₀ = w := fun w ↦
    Submodule.mem_span_singleton.mp (hspanW ▸ Submodule.mem_top)
  choose coord hcoord using hcoord
  have hcoord_inj : ∀ c₁ c₂ : K, c₁ • w₀ = c₂ • w₀ → c₁ = c₂ := fun c₁ c₂ h ↦ by
    have h0 : (c₁ - c₂) • w₀ = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw₀)
  let φ : W →ₗ[K] K :=
    { toFun := coord
      map_add' := fun x y ↦ hcoord_inj _ _ (by rw [add_smul, hcoord x, hcoord y, hcoord (x + y)])
      map_smul' := fun k x ↦ hcoord_inj _ _ (by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hcoord x, hcoord (k • x)]) }
  have hφ_inv : ∀ w : W, φ w • w₀ = w := fun w ↦ hcoord w
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by rw [← hφ_inv x, ← hφ_inv y, hxy]
  let J₀ : Submodule (𝓞 K) K := M.map (φ.restrictScalars (𝓞 K))
  have hJ₀_frac : _root_.IsFractional (𝓞 K)⁰ J₀ := by
    obtain ⟨S, hS⟩ := hM.fg
    have hfg : J₀ = Submodule.span (𝓞 K) ((S.image φ : Finset K) : Set K) := by
      dsimp only [J₀]
      rw [← hS, Submodule.map_span]
      congr 1; ext x; simp
    exact FractionalIdeal.isFractional_of_fg ⟨S.image φ, hfg.symm⟩
  let J : FractionalIdeal (𝓞 K)⁰ K := ⟨J₀, hJ₀_frac⟩
  have hJ_ne : J ≠ 0 := by
    intro hJ0
    have hmem_ker : ∀ w ∈ Submodule.span K (M : Set W), φ w = 0 := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem x hx =>
        have hxJ : φ x ∈ J := Submodule.mem_map_of_mem hx
        rw [hJ0] at hxJ
        simpa using hxJ
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul k a _ ha => rw [map_smul, ha, smul_zero]
    have hφ0 : φ w₀ = 0 := hmem_ker w₀ (hM.span_eq_top ▸ Submodule.mem_top)
    exact hw₀ (by simpa [hφ0] using (hφ_inv w₀).symm)
  let Ju : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 J hJ_ne
  have h1_mul : (1 : K) ∈ ((Ju : FractionalIdeal (𝓞 K)⁰ K) *
      (Ju⁻¹ : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [mul_inv_cancel₀ (Units.ne_zero Ju)]
    exact FractionalIdeal.one_mem_one (𝓞 K)⁰
  have h1_smul : (1 : K) ∈ (Ju : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule *
      (Ju⁻¹ : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
    rw [← FractionalIdeal.coeToSubmodule_mul]
    exact h1_mul
  have hs_ex : ∃ (n : ℕ) (a : Fin n → M) (b : Fin n → K),
      (∀ i, b i ∈ (Ju⁻¹ : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule) ∧
      ∑ i, φ (a i : W) * b i = 1 := by
    refine Submodule.mul_induction_on h1_smul (fun x hx y hy ↦ ?_) ?_
    · obtain ⟨m, hmM, rfl⟩ := hx
      exact ⟨1, fun _ ↦ ⟨m, hmM⟩, fun _ ↦ y, fun _ ↦ hy, by simp⟩
    · rintro x y ⟨n₁, a₁, b₁, hb₁, hsum₁⟩ ⟨n₂, a₂, b₂, hb₂, hsum₂⟩
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun i ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j ↦ by simp [hb₁ j]) (fun j ↦ by simp [hb₂ j]) i
      · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
        rw [hsum₁, hsum₂]
  obtain ⟨n, a, b, hb, hsum⟩ := hs_ex
  have hv_ex : ∀ i : Fin n, ∃ v : L, f v = a i := fun i ↦ hf (a i)
  choose v hv using hv_ex
  have hmem_O : ∀ (m : M) (i : Fin n),
      ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = φ (m : W) * b i := fun m i ↦ by
    have hmJ : φ (m : W) ∈ (Ju : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule :=
      Submodule.mem_map_of_mem m.2
    have hprod : φ (m : W) * b i ∈ ((Ju : FractionalIdeal (𝓞 K)⁰ K) *
        (Ju⁻¹ : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
      rw [FractionalIdeal.coeToSubmodule_mul]
      exact Submodule.mul_mem_mul hmJ (hb i)
    rw [mul_inv_cancel₀ (Units.ne_zero Ju)] at hprod
    simpa [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff] using hprod
  choose r_fn hr_fn using hmem_O
  refine ⟨{
    toFun := fun m ↦ ∑ i : Fin n, r_fn m i • v i
    map_add' := fun m₁ m₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; congr 1
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_add, hr_fn, hr_fn, hr_fn, Submodule.coe_add, map_add, add_mul]
    map_smul' := fun c m ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [RingHom.id_apply, map_mul, hr_fn, hr_fn, SetLike.val_smul, ← algebraMap_smul K c,
        map_smul, smul_eq_mul, mul_assoc]
  }, fun m ↦ ?_⟩
  apply Subtype.ext; apply hφ_inj
  calc
    φ ((f (∑ i : Fin n, r_fn m i • v i) : M) : W)
        = φ ((∑ i : Fin n, r_fn m i • f (v i) : M) : W) := by simp only [map_sum, map_smul]
    _ = ∑ i : Fin n, algebraMap (𝓞 K) K (r_fn m i) * φ ((a i : M) : W) := by
          rw [Submodule.coe_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hv, SetLike.val_smul, ← algebraMap_smul K, map_smul, smul_eq_mul]
    _ = ∑ i : Fin n, (φ (m : W) * b i) * φ ((a i : M) : W) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hr_fn]
    _ = φ (m : W) * ∑ i : Fin n, φ ((a i : M) : W) * b i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = φ (m : W) := by rw [hsum, mul_one]

private lemma exists_section_quotient_aux :
    ∀ (d : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
      [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (U : Submodule K V),
      Module.finrank K (V ⧸ U) = d →
      ∃ s : (E.quotient U).lattice →ₗ[𝓞 K] E.lattice,
        ∀ q : (E.quotient U).lattice, U.mkQ (s q : V) = (q : V ⧸ U) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ _ E U hd
    have : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have htop : U = ⊤ := by
      have := Submodule.finrank_quotient_add_finrank U
      rw [hd, zero_add] at this
      exact Submodule.eq_top_of_finrank_eq this
    have : Subsingleton (V ⧸ U) := by rw [htop]; infer_instance
    refine ⟨0, fun q ↦ Subsingleton.elim _ _⟩
  | succ d ih =>
    intro V _ _ _ _ E U hd
    have : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    let b : Basis (Fin (d + 1)) K (V ⧸ U) := Module.finBasisOfFinrankEq K (V ⧸ U) hd
    let ψ : V →ₗ[K] K := (b.coord (Fin.last d)).comp U.mkQ
    have hψ_surj : Function.Surjective ψ := by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective U (b (Fin.last d))
      intro k
      refine ⟨k • v, ?_⟩
      simp [ψ, hv]
    let U₁ : Submodule K V := LinearMap.ker ψ
    have hUU₁ : U ≤ U₁ := fun u hu ↦ by
      change (b.coord (Fin.last d)) (U.mkQ u) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]
    have hV_U₁_rk : Module.finrank K (V ⧸ U₁) = 1 := by
      have e : (V ⧸ U₁) ≃ₗ[K] K := ψ.quotKerEquivOfSurjective hψ_surj
      rw [LinearEquiv.finrank_eq e, Module.finrank_self]
    have hU₁_sub_rk : Module.finrank K (↥U₁ ⧸ U.comap U₁.subtype) = d := by
      have h1 : Module.finrank K (V ⧸ U₁) + Module.finrank K U₁ = Module.finrank K V :=
        Submodule.finrank_quotient_add_finrank U₁
      have h2 : Module.finrank K (V ⧸ U) + Module.finrank K U = Module.finrank K V :=
        Submodule.finrank_quotient_add_finrank U
      have h3 : Module.finrank K (↥U₁ ⧸ U.comap U₁.subtype) +
          Module.finrank K (U.comap U₁.subtype) = Module.finrank K U₁ :=
        Submodule.finrank_quotient_add_finrank _
      have hcomap : (U.comap U₁.subtype).map U₁.subtype = U := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hUU₁]
      have hfin_comap : Module.finrank K (U.comap U₁.subtype) = Module.finrank K U := by
        have e : ↥(U.comap U₁.subtype) ≃ₗ[K] ↥U :=
          ((U.comap U₁.subtype).equivMapOfInjective U₁.subtype U₁.injective_subtype).trans
            (LinearEquiv.ofEq _ _ hcomap)
        exact LinearEquiv.finrank_eq e
      omega
    let π₂ : E.lattice →ₗ[𝓞 K] (E.quotient U₁).lattice :=
      { toFun := fun v ↦ ⟨U₁.mkQ v.1, E.mem_quotient_lattice U₁ _ |>.mpr ⟨v.1, v.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (by simp)
        map_smul' := fun r x ↦ Subtype.ext (by
          dsimp only
          rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, ← algebraMap_smul K r,
            ← algebraMap_smul K r, map_smul]) }
    have hπ₂_surj : Function.Surjective π₂ := by
      rintro ⟨q, hq⟩
      obtain ⟨v, hv, rfl⟩ := (E.mem_quotient_lattice U₁ q).mp hq
      exact ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨s₂, hs₂⟩ := exists_splitting_onto_rank_one hV_U₁_rk
      (E.quotient U₁).lattice (E.quotient U₁).isLattice π₂ hπ₂_surj
    let U₀ : Submodule K U₁ := U.comap U₁.subtype
    let E₁ : HermitianLattice K U₁ := E.subspace U₁
    obtain ⟨s₁, hs₁⟩ := ih U₁ E₁ U₀ hU₁_sub_rk
    let p_incl : (↥U₁ ⧸ U₀) →ₗ[K] (V ⧸ U) :=
      U₀.liftQ (U.mkQ.comp U₁.subtype) fun u hu ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hu
    have hp_incl_apply : ∀ u : U₁, p_incl (U₀.mkQ u) = U.mkQ u.1 := fun _ ↦ rfl
    have hp_incl_inj : Function.Injective p_incl := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨u, rfl⟩ := U₀.mkQ_surjective x
      rw [hp_incl_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    let f₂ : (V ⧸ U) →ₗ[K] (V ⧸ U₁) :=
      U.liftQ U₁.mkQ fun u hu ↦ by
        simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hUU₁ hu
    have hf₂_apply : ∀ v : V, f₂ (U.mkQ v) = U₁.mkQ v := fun _ ↦ rfl
    let q₂ : (E.quotient U).lattice →ₗ[𝓞 K] (E.quotient U₁).lattice :=
      { toFun := fun q ↦ ⟨f₂ q.1, by
          obtain ⟨v, hv, hvq⟩ := (E.mem_quotient_lattice U q.1).mp q.2
          rw [← hvq, hf₂_apply]
          exact (E.mem_quotient_lattice U₁ _).mpr ⟨v, hv, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add f₂ x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          dsimp only
          rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, ← algebraMap_smul K r,
            ← algebraMap_smul K r, map_smul]) }
    have hrem : ∀ q : (E.quotient U).lattice,
        ∃ z : (E₁.quotient U₀).lattice, p_incl z.1 = q.1 - U.mkQ (s₂ (q₂ q) : V) := fun q ↦ by
      obtain ⟨v, hv, hvq⟩ := (E.mem_quotient_lattice U q.1).mp q.2
      have hU₁_eq : U₁.mkQ (s₂ (q₂ q) : V) = U₁.mkQ v := by
        calc
          U₁.mkQ (s₂ (q₂ q) : V) = (π₂ (s₂ (q₂ q)) : V ⧸ U₁) := rfl
          _ = (q₂ q : V ⧸ U₁) := by rw [hs₂]
          _ = f₂ (U.mkQ v) := by rw [hvq]; rfl
          _ = U₁.mkQ v := rfl
      have hmem_U₁ : v - (s₂ (q₂ q) : V) ∈ U₁ := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hU₁_eq, sub_self]
      have hmem_E₁ : (⟨v - (s₂ (q₂ q) : V), hmem_U₁⟩ : U₁) ∈ E₁.lattice := by
        rw [E.mem_subspace_lattice]
        exact Submodule.sub_mem _ hv (s₂ (q₂ q)).2
      refine ⟨⟨U₀.mkQ ⟨v - (s₂ (q₂ q) : V), hmem_U₁⟩,
          (E₁.mem_quotient_lattice U₀ _).mpr ⟨_, hmem_E₁, rfl⟩⟩, ?_⟩
      rw [hp_incl_apply, map_sub, hvq]
    classical
    choose proj_fn hproj_fn using hrem
    let proj_to_E₁ : (E.quotient U).lattice →ₗ[𝓞 K] (E₁.quotient U₀).lattice :=
      { toFun := proj_fn
        map_add' := fun x y ↦ Subtype.ext (hp_incl_inj (by
          rw [Submodule.coe_add, map_add, hproj_fn, hproj_fn, hproj_fn]
          simp only [Submodule.coe_add, map_add]
          abel))
        map_smul' := fun r x ↦ Subtype.ext (hp_incl_inj (by
          have h1 : p_incl (proj_fn (r • x) : ↥U₁ ⧸ U₀) =
              algebraMap (𝓞 K) K r • ((x : V ⧸ U) - U.mkQ (s₂ (q₂ x) : V)) := by
            rw [hproj_fn (r • x), SetLike.val_smul, map_smul, map_smul, SetLike.val_smul]
            have hsm1 : r • (x : V ⧸ U) = algebraMap (𝓞 K) K r • (x : V ⧸ U) :=
              (algebraMap_smul K r _).symm
            have hsm2 : r • (s₂ (q₂ x) : V) = algebraMap (𝓞 K) K r • (s₂ (q₂ x) : V) :=
              (algebraMap_smul K r _).symm
            rw [hsm1, hsm2, map_smul, smul_sub]
          have h2 : p_incl ↑((RingHom.id (𝓞 K)) r • proj_fn x) =
              algebraMap (𝓞 K) K r • ((x : V ⧸ U) - U.mkQ (s₂ (q₂ x) : V)) := by
            rw [RingHom.id_apply, SetLike.val_smul, ← algebraMap_smul K r, map_smul, hproj_fn x]
          exact h1.trans h2.symm)) }
    refine ⟨{
      toFun := fun q ↦ ⟨(s₁ (proj_to_E₁ q) : U₁).1 + (s₂ (q₂ q) : V),
        Submodule.add_mem _ (by
          have hmem : (s₁ (proj_to_E₁ q) : U₁) ∈ E₁.lattice := (s₁ (proj_to_E₁ q)).2
          rwa [E.mem_subspace_lattice] at hmem) (s₂ (q₂ q)).2⟩
      map_add' := fun x y ↦ Subtype.ext (by
        dsimp only; simp only [map_add, Submodule.coe_add]; abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        dsimp only; simp only [map_smul, SetLike.val_smul, smul_add]; rfl)
    }, fun q ↦ ?_⟩
    change U.mkQ ((s₁ (proj_to_E₁ q) : U₁).1 + (s₂ (q₂ q) : V)) = q.1
    rw [map_add]
    have h1 : U.mkQ (s₁ (proj_to_E₁ q) : U₁).1 = p_incl (U₀.mkQ (s₁ (proj_to_E₁ q) : U₁)) := rfl
    rw [h1, hs₁ (proj_to_E₁ q), show proj_to_E₁ q = proj_fn q from rfl, hproj_fn q,
      sub_add_cancel]

/-- Every short exact sequence $0 \to \Lambda_U \to \Lambda \to \Lambda_{V/U} \to 0$ of
$\mathcal{O}_K$-lattices admits an $\mathcal{O}_K$-linear splitting. -/
theorem HermitianLattice.exists_section_quotient_lattice (E : HermitianLattice K V)
    (U : Submodule K V) :
    ∃ s : (E.quotient U).lattice →ₗ[𝓞 K] E.lattice,
      ∀ q : (E.quotient U).lattice, U.mkQ (s q : V) = (q : V ⧸ U) :=
  exists_section_quotient_aux (Module.finrank K (V ⧸ U)) V E U rfl

end SplittingHelpers

section FinitePlaceGauge

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

lemma count_unitOfPrime_zpow (p q : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    FractionalIdeal.count K q ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = by
    classical
    exact if q = p then n else 0 := by
  classical
  let D : ArakelovDivisor K := ArakelovDivisor.ofFinite (Finsupp.single p (-n))
  have hD : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
    congr 1
    rw [ArakelovDivisor.fractionalIdeal_def, ArakelovDivisor.ofFinite_finPart,
      Finsupp.prod_single_index (by simp), neg_neg]
  rw [← hD, ArakelovDivisor.count_fractionalIdeal, ArakelovDivisor.ofFinite_finPart]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [Finsupp.single_eq_of_ne hqp, hqp]

lemma count_le_count_of_le {I J : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (hIJ : I ≤ J) (q : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K q J ≤ FractionalIdeal.count K q I := by
  have hdiv_le : I / J ≤ 1 := by
    calc
      I / J = I * J⁻¹ := div_eq_mul_inv I J
      _ ≤ J * J⁻¹ := mul_le_mul_of_nonneg_right hIJ bot_le
      _ = 1 := mul_inv_cancel₀ hJ
  have hdiv_ne : I / J ≠ 0 := div_ne_zero hI hJ
  let H₀ : Ideal (𝓞 K) :=
    Submodule.comap (Algebra.linearMap (𝓞 K) K) (I / J).coeToSubmodule
  have hH₀_coe : (H₀ : FractionalIdeal (𝓞 K)⁰ K) = I / J := by
    apply FractionalIdeal.ext
    intro x
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := by
        simpa [FractionalIdeal.mem_one_iff] using hdiv_le hx
      exact ⟨a, by simpa [H₀, ha] using hx, ha⟩
  have hH₀_ne : H₀ ≠ ⊥ := by
    intro h0
    apply hdiv_ne
    rw [← hH₀_coe, FractionalIdeal.coeIdeal_eq_zero]
    exact h0
  have hcnt_nonneg : 0 ≤ FractionalIdeal.count K q (I / J) := by
    rw [← hH₀_coe, FractionalIdeal.count_coeIdeal K q hH₀_ne]
    exact Int.natCast_nonneg _
  rw [FractionalIdeal.count_div K q hI hJ] at hcnt_nonneg
  linarith

lemma le_of_forall_count_le (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : ∀ q : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K q (J : FractionalIdeal (𝓞 K)⁰ K) ≤
        FractionalIdeal.count K q (I : FractionalIdeal (𝓞 K)⁰ K)) :
    (I : FractionalIdeal (𝓞 K)⁰ K) ≤ (J : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [← ArakelovDivisor.fractionalIdeal_ofFractionalIdeal I,
    ← ArakelovDivisor.fractionalIdeal_ofFractionalIdeal J]
  apply ArakelovDivisor.fractionalIdeal_mono_of_finPart_le
  intro q
  rw [ArakelovDivisor.ofFractionalIdeal_finPart_apply,
    ArakelovDivisor.ofFractionalIdeal_finPart_apply]
  exact neg_le_neg (h q)

lemma adicAbv_eq_absNorm_zpow_neg_count (p : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) :
    HeightOneSpectrum.adicAbv K p x =
      (p.asIdeal.absNorm : ℝ) ^
        (-FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)) := by
  have hpos : 0 < HeightOneSpectrum.adicAbv K p x := (HeightOneSpectrum.adicAbv K p).pos hx
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  apply Real.log_injOn_pos hpos (zpow_pos habs_pos _)
  rw [HeightOneSpectrum.log_adicAbv, Real.log_zpow]
  have hcnt := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation (A := 𝓞 K) (K := K) p
    (Units.mk0 x hx)
  rw [coe_toPrincipalIdeal, Units.val_mk0] at hcnt
  have hlog : ((p.valuation K x).log : ℝ) =
      ((-FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) : ℤ) : ℝ) := by
    exact_mod_cast (neg_eq_iff_eq_neg.mp hcnt.symm)
  rw [hlog]

private lemma finitePlace_mk_apply_eq_adicAbv (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    (NumberField.FinitePlace.mk p) x = HeightOneSpectrum.adicAbv K p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos1 : 0 < (NumberField.FinitePlace.mk p) x :=
      ((NumberField.FinitePlace.mk p).1).pos hx
    have hpos2 : 0 < HeightOneSpectrum.adicAbv K p x :=
      (HeightOneSpectrum.adicAbv K p).pos hx
    have hm : (NumberField.FinitePlace.mk p).maximalIdeal = p := by
      rw [← NumberField.FinitePlace.mk_eq_iff]
      exact NumberField.FinitePlace.mk_maximalIdeal _
    apply Real.log_injOn_pos hpos1 hpos2
    rw [NumberField.FinitePlace.apply_eq_absNorm_zpow _ hx, hm, Real.log_zpow,
      HeightOneSpectrum.log_adicAbv]

private lemma exists_mem_primeZPow_not_succ (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    ∃ c : K, c ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ∧
      c ∉ ((p.unitOfPrime K ^ (n + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ∧ c ≠ 0 := by
  have hnotle : ¬ (((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) ≤
      ((p.unitOfPrime K ^ (n + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) := by
    intro hle
    have hcnt := count_le_count_of_le (Units.ne_zero _) (Units.ne_zero _) hle p
    rw [count_unitOfPrime_zpow, count_unitOfPrime_zpow] at hcnt
    simp only [ite_true] at hcnt
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnotle
  obtain ⟨c, hcn, hcns⟩ := hnotle
  refine ⟨c, hcn, hcns, ?_⟩
  rintro rfl
  exact hcns (Submodule.zero_mem _)

private lemma count_spanSingleton_of_mem_not_succ (p : HeightOneSpectrum (𝓞 K)) (n : ℤ)
    {c : K} (hcn : c ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K))
    (hcns : c ∉ ((p.unitOfPrime K ^ (n + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) (hc0 : c ≠ 0) :
    (∀ q : HeightOneSpectrum (𝓞 K), q ≠ p →
      0 ≤ FractionalIdeal.count K q (FractionalIdeal.spanSingleton (𝓞 K)⁰ c)) ∧
    FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) = n := by
  classical
  have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ c ≤
      ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.spanSingleton_le_iff_mem]
    exact hcn
  have hspan_ne : FractionalIdeal.spanSingleton (𝓞 K)⁰ c ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0
  have hcnt_all : ∀ q : HeightOneSpectrum (𝓞 K),
      (if q = p then n else 0) ≤
        FractionalIdeal.count K q (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) := fun q ↦ by
    have h := count_le_count_of_le hspan_ne (Units.ne_zero _) hspan_le q
    rwa [count_unitOfPrime_zpow] at h
  have hq_nonneg : ∀ q : HeightOneSpectrum (𝓞 K), q ≠ p →
      0 ≤ FractionalIdeal.count K q (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) := fun q hqp ↦ by
    have h := hcnt_all q
    simpa [hqp] using h
  have hp_ge : n ≤ FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) := by
    have h := hcnt_all p
    simpa using h
  refine ⟨hq_nonneg, le_antisymm ?_ hp_ge⟩
  by_contra hgt
  push Not at hgt
  have hp_succ : n + 1 ≤ FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) :=
    hgt
  let cu : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) hspan_ne
  have hle_succ : (cu : FractionalIdeal (𝓞 K)⁰ K) ≤
      ((p.unitOfPrime K ^ (n + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    apply le_of_forall_count_le
    intro q
    rw [count_unitOfPrime_zpow]
    by_cases hqp : q = p
    · subst hqp
      simpa [cu] using hp_succ
    · simpa [cu, hqp] using hq_nonneg q hqp
  apply hcns
  exact hle_succ (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ c)

lemma exists_mem_unitOfPrime_zpow_adicAbv_eq (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    ∃ c : K, c ≠ 0 ∧ c ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) ∧
      HeightOneSpectrum.adicAbv K p c = (p.asIdeal.absNorm : ℝ) ^ (-n) := by
  obtain ⟨c, hcn, hcns, hc0⟩ := exists_mem_primeZPow_not_succ p n
  obtain ⟨_, hcp⟩ := count_spanSingleton_of_mem_not_succ p n hcn hcns hc0
  exact ⟨c, hc0, hcn, by rw [adicAbv_eq_absNorm_zpow_neg_count p hc0, hcp]⟩

lemma adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow
    (p : HeightOneSpectrum (𝓞 K)) (k : ℤ) (a : K) :
    HeightOneSpectrum.adicAbv K p a ≤ (p.asIdeal.absNorm : ℝ) ^ (-k) ↔
      ∃ t : 𝓞 K, t ∉ p.asIdeal ∧ (algebraMap (𝓞 K) K t) * a ∈
        ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  constructor
  · intro ha
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨1, p.isPrime.one_notMem, ?_⟩
      rw [mul_zero]
      exact Submodule.zero_mem _
    obtain ⟨c, hcn, hcns, hc0⟩ := exists_mem_primeZPow_not_succ p k
    obtain ⟨_, hcp⟩ := count_spanSingleton_of_mem_not_succ p k hcn hcns hc0
    have hc_abv : HeightOneSpectrum.adicAbv K p c = (p.asIdeal.absNorm : ℝ) ^ (-k) := by
      rw [adicAbv_eq_absNorm_zpow_neg_count p hc0, hcp]
    have hdiv_abv : HeightOneSpectrum.adicAbv K p (a / c) ≤ 1 := by
      rw [map_div₀, hc_abv]
      exact (div_le_one (zpow_pos habs_pos _)).mpr ha
    have hdiv_fp : NumberField.FinitePlace.mk p (a / c) ≤ 1 := by
      rwa [finitePlace_mk_apply_eq_adicAbv]
    obtain ⟨t, ht1, htrange⟩ :=
      NumberField.FinitePlace.exists_apply_eq_one_forall_mul_mem_range
        (NumberField.FinitePlace.mk p) (ι := Unit) (u := fun _ ↦ a / c) fun _ ↦ hdiv_fp
    have htabv : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K t) = 1 :=
      (finitePlace_mk_apply_eq_adicAbv p (algebraMap (𝓞 K) K t)).symm.trans ht1
    have ht_notMem : t ∉ p.asIdeal := by
      intro htp
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, map_zero, map_zero] at htabv
        exact one_ne_zero htabv.symm
      have htK0 : algebraMap (𝓞 K) K t ≠ 0 :=
        FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne ht0
      have hcnt_t : 1 ≤ FractionalIdeal.count K p
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t)) := by
        have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) ≤
            (p.unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [FractionalIdeal.spanSingleton_le_iff_mem,
            IsDedekindDomain.HeightOneSpectrum.coe_unitOfPrime]
          exact Submodule.mem_map_of_mem htp
        have hc := count_le_count_of_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr htK0)
          (Units.ne_zero _) hle p
        have h1 : FractionalIdeal.count K p (p.unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
          have := count_unitOfPrime_zpow p p 1
          simpa using this
        linarith
      rw [adicAbv_eq_absNorm_zpow_neg_count p htK0] at htabv
      have hlt : (p.asIdeal.absNorm : ℝ) ^
          (-FractionalIdeal.count K p
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t))) < 1 := by
        rw [← zpow_zero (p.asIdeal.absNorm : ℝ)]
        exact zpow_lt_zpow_right₀ h1lt (by linarith)
      linarith
    obtain ⟨b, hb⟩ := htrange ()
    refine ⟨t, ht_notMem, ?_⟩
    have heq : algebraMap (𝓞 K) K t * a = algebraMap (𝓞 K) K b * c := by
      have : algebraMap (𝓞 K) K t * (a / c) = algebraMap (𝓞 K) K b := hb.symm
      calc
        algebraMap (𝓞 K) K t * a = (algebraMap (𝓞 K) K t * (a / c)) * c := by
          field_simp [hc0]
        _ = algebraMap (𝓞 K) K b * c := by rw [this]
    rw [heq, ← Algebra.smul_def b c]
    exact Submodule.smul_mem _ b hcn
  · rintro ⟨t, ht_notMem, hmem⟩
    by_cases ha0 : a = 0
    · subst ha0; rw [map_zero]; exact (zpow_pos habs_pos _).le
    have ht0 : t ≠ 0 := fun h0 ↦ ht_notMem (h0 ▸ p.asIdeal.zero_mem)
    have htK0 : algebraMap (𝓞 K) K t ≠ 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne ht0
    have hcnt_t : FractionalIdeal.count K p
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t)) = 0 :=
      FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem (K := K) p ht_notMem
    have htabv : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K t) = 1 := by
      rw [adicAbv_eq_absNorm_zpow_neg_count p htK0, hcnt_t, neg_zero, zpow_zero]
    have hta_ne : algebraMap (𝓞 K) K t * a ≠ 0 := mul_ne_zero htK0 ha0
    have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t * a) ≤
        ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact hmem
    have hcnt := count_le_count_of_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hta_ne)
      (Units.ne_zero _) hle p
    rw [count_unitOfPrime_zpow] at hcnt
    simp only [ite_true] at hcnt
    have hta_abv : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K t * a) ≤
        (p.asIdeal.absNorm : ℝ) ^ (-k) := by
      rw [adicAbv_eq_absNorm_zpow_neg_count p hta_ne]
      exact zpow_le_zpow_right₀ h1lt.le (neg_le_neg hcnt)
    rwa [map_mul, htabv, one_mul] at hta_abv

/-- For any invertible fractional ideal $I$ and prime $\mathfrak{p}$ of $\mathcal{O}_K$ with
$k = v_{\mathfrak{p}}(I)$, there exists $s \in \mathcal{O}_K \setminus \mathfrak{p}$ clearing all
non-$\mathfrak{p}$ denominators so that $(s) I \subseteq \mathfrak{p}^k$. -/
theorem exists_notMem_ideal_mul_fractionalIdeal_le_unitOfPrime_zpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (p : HeightOneSpectrum (𝓞 K)) :
    ∃ s : 𝓞 K, s ∉ p.asIdeal ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K s) *
        (I : FractionalIdeal (𝓞 K)⁰ K) ≤
      ((p.unitOfPrime K ^ FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let k : ℤ := FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K)
  obtain ⟨d, hd_nzd, hd⟩ := (I : FractionalIdeal (𝓞 K)⁰ K).2
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd0
  let J₀ : Ideal (𝓞 K) :=
    { carrier := {a : 𝓞 K |
        algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K d ∈ (I : FractionalIdeal (𝓞 K)⁰ K)}
      zero_mem' := by
        change algebraMap (𝓞 K) K 0 / algebraMap (𝓞 K) K d ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
        simp only [map_zero, zero_div]
        exact Submodule.zero_mem _
      add_mem' := fun {a b} ha hb ↦ by
        change algebraMap (𝓞 K) K (a + b) / algebraMap (𝓞 K) K d ∈
          (I : FractionalIdeal (𝓞 K)⁰ K)
        rw [map_add, add_div]
        exact Submodule.add_mem _ ha hb
      smul_mem' := fun c x hx ↦ by
        change algebraMap (𝓞 K) K (c * x) / algebraMap (𝓞 K) K d ∈
          (I : FractionalIdeal (𝓞 K)⁰ K)
        have hsm : algebraMap (𝓞 K) K (c * x) / algebraMap (𝓞 K) K d =
            c • (algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K d) := by
          rw [map_mul, mul_div_assoc, ← Algebra.smul_def]
        rw [hsm]
        exact Submodule.smul_mem _ c hx }
  obtain ⟨S₀, hS₀⟩ := (IsNoetherian.noetherian J₀ : J₀.FG)
  let S : Finset K :=
    S₀.image (fun a ↦ algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K d)
  have hS_eq : Submodule.span (𝓞 K) (S : Set K) =
      (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨a, haS, rfl⟩ := hx
      exact (hS₀ ▸ Submodule.subset_span haS : a ∈ J₀)
    · intro x hx
      obtain ⟨a, ha⟩ := hd x hx
      have hx_eq : x = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K d := by
        rw [eq_div_iff hdK, mul_comm, ← Algebra.smul_def]
        exact ha.symm
      have haJ : a ∈ J₀ := by
        change algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K d ∈
          (I : FractionalIdeal (𝓞 K)⁰ K)
        rw [← hx_eq]
        exact hx
      have ha_span : a ∈ Submodule.span (𝓞 K) (S₀ : Set (𝓞 K)) := hS₀ ▸ haJ
      have hdiv : ∀ b ∈ Submodule.span (𝓞 K) (S₀ : Set (𝓞 K)),
          algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K d ∈
            Submodule.span (𝓞 K) (S : Set K) := fun b hb ↦ by
        induction hb using Submodule.span_induction with
        | mem s hs =>
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
        | zero => simp
        | add u v _ _ hu hv =>
          rw [map_add, add_div]
          exact Submodule.add_mem _ hu hv
        | smul r u _ hu =>
          have hsm : algebraMap (𝓞 K) K (r • u) / algebraMap (𝓞 K) K d =
              r • (algebraMap (𝓞 K) K u / algebraMap (𝓞 K) K d) := by
            rw [smul_eq_mul, map_mul, mul_div_assoc, ← Algebra.smul_def]
          rw [hsm]
          exact Submodule.smul_mem _ r hu
      rw [hx_eq]
      exact hdiv a ha_span
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  obtain ⟨c, hcn, hcns, hc0⟩ := exists_mem_primeZPow_not_succ p k
  obtain ⟨_, hcp⟩ := count_spanSingleton_of_mem_not_succ p k hcn hcns hc0
  have hc_abv : HeightOneSpectrum.adicAbv K p c = (p.asIdeal.absNorm : ℝ) ^ (-k) := by
    rw [adicAbv_eq_absNorm_zpow_neg_count p hc0, hcp]
  have hS_bd : ∀ x : S, (NumberField.FinitePlace.mk p) ((x : K) / c) ≤ 1 := fun x ↦ by
    rw [finitePlace_mk_apply_eq_adicAbv, map_div₀, hc_abv]
    refine (div_le_one (zpow_pos habs_pos _)).mpr ?_
    by_cases hx0 : (x : K) = 0
    · rw [hx0, map_zero]; exact (zpow_pos habs_pos _).le
    have hxI : (x : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      have : (x : K) ∈ Submodule.span (𝓞 K) (S : Set K) := Submodule.subset_span x.2
      rwa [hS_eq] at this
    have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) ≤
        (I : FractionalIdeal (𝓞 K)⁰ K) := FractionalIdeal.spanSingleton_le_iff_mem.mpr hxI
    have hcnt := count_le_count_of_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)
      (Units.ne_zero I) hspan_le p
    rw [adicAbv_eq_absNorm_zpow_neg_count p hx0]
    exact zpow_le_zpow_right₀ h1lt.le (neg_le_neg hcnt)
  obtain ⟨s, hs1, hsrange⟩ :=
    NumberField.FinitePlace.exists_apply_eq_one_forall_mul_mem_range
      (NumberField.FinitePlace.mk p) (ι := S) (u := fun x ↦ (x : K) / c) hS_bd
  have hs_abv : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K s) = 1 :=
    (finitePlace_mk_apply_eq_adicAbv p (algebraMap (𝓞 K) K s)).symm.trans hs1
  have hs_notMem : s ∉ p.asIdeal := by
    intro hsp
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at hs_abv
      exact one_ne_zero hs_abv.symm
    have hsK0 : algebraMap (𝓞 K) K s ≠ 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hs0
    have hcnt_s : 1 ≤ FractionalIdeal.count K p
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K s)) := by
      have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K s) ≤
          (p.unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [FractionalIdeal.spanSingleton_le_iff_mem,
          IsDedekindDomain.HeightOneSpectrum.coe_unitOfPrime]
        exact Submodule.mem_map_of_mem hsp
      have hc := count_le_count_of_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hsK0)
        (Units.ne_zero _) hle p
      have h1 : FractionalIdeal.count K p (p.unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
        have := count_unitOfPrime_zpow p p 1
        simpa using this
      linarith
    rw [adicAbv_eq_absNorm_zpow_neg_count p hsK0] at hs_abv
    have hlt : (p.asIdeal.absNorm : ℝ) ^
        (-FractionalIdeal.count K p
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K s))) < 1 := by
      rw [← zpow_zero (p.asIdeal.absNorm : ℝ)]
      exact zpow_lt_zpow_right₀ h1lt (by linarith)
    linarith
  have hmul_I : ∀ y ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule,
      algebraMap (𝓞 K) K s * y ∈ ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := fun y hy ↦ by
    rw [← hS_eq] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hsrange ⟨x, hx⟩
      have heq : algebraMap (𝓞 K) K s * x = algebraMap (𝓞 K) K b * c := by
        have : algebraMap (𝓞 K) K s * (x / c) = algebraMap (𝓞 K) K b := hb.symm
        calc
          algebraMap (𝓞 K) K s * x = (algebraMap (𝓞 K) K s * (x / c)) * c := by
            field_simp [hc0]
          _ = algebraMap (𝓞 K) K b * c := by rw [this]
      rw [heq, ← Algebra.smul_def b c]
      exact Submodule.smul_mem _ b hcn
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have heq : algebraMap (𝓞 K) K s * (r • a) = r • (algebraMap (𝓞 K) K s * a) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [heq]
      exact Submodule.smul_mem _ r ha
  refine ⟨s, hs_notMem, ?_⟩
  intro z hz
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha y hy
    rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_spanSingleton] at ha
    obtain ⟨r, rfl⟩ := ha
    have heq : (r • algebraMap (𝓞 K) K s) * y = r • (algebraMap (𝓞 K) K s * y) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [heq]
    exact Submodule.smul_mem _ r (hmul_I y hy)
  · intro u v hu hv
    exact Submodule.add_mem _ hu hv

/-- Dual local inclusion at $\mathfrak{p}$: for any invertible fractional ideal $I$ with
$k = v_{\mathfrak{p}}(I)$, there exists $t \in \mathcal{O}_K \setminus \mathfrak{p}$ with
$(t) \mathfrak{p}^k \subseteq I$. -/
theorem exists_notMem_ideal_mul_unitOfPrime_zpow_le_fractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (p : HeightOneSpectrum (𝓞 K)) :
    ∃ t : 𝓞 K, t ∉ p.asIdeal ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
        ((p.unitOfPrime K ^ FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤
      (I : FractionalIdeal (𝓞 K)⁰ K) := by
  let k : ℤ := FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K)
  have hcnt_inv : FractionalIdeal.count K p ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = -k := by
    have hdiv : ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        1 / (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [one_div, Units.val_inv_eq_inv_val]
    rw [hdiv, FractionalIdeal.count_div K p one_ne_zero (Units.ne_zero I)]
    have h1 : FractionalIdeal.count K p (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
      have := count_unitOfPrime_zpow p p 0
      simpa using this
    rw [h1, zero_sub]
  obtain ⟨t, ht, hle⟩ := exists_notMem_ideal_mul_fractionalIdeal_le_unitOfPrime_zpow I⁻¹ p
  rw [hcnt_inv] at hle
  refine ⟨t, ht, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hle
    (bot_le : (0 : FractionalIdeal (𝓞 K)⁰ K) ≤
      (I : FractionalIdeal (𝓞 K)⁰ K) *
        ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
  have hL : (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) *
        ((I : FractionalIdeal (𝓞 K)⁰ K) *
          ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K)) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
        ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
    calc
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
            ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) *
          ((I : FractionalIdeal (𝓞 K)⁰ K) *
            ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K))
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
              ((((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) *
                (I : FractionalIdeal (𝓞 K)⁰ K)) *
                ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K)) := by ring
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
            (1 * ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K t) *
            ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by rw [one_mul]
  have hR : ((p.unitOfPrime K ^ (-k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) *
        ((I : FractionalIdeal (𝓞 K)⁰ K) *
          ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K)) =
      (I : FractionalIdeal (𝓞 K)⁰ K) := by
    calc
      ((p.unitOfPrime K ^ (-k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) *
          ((I : FractionalIdeal (𝓞 K)⁰ K) *
            ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K))
          = (I : FractionalIdeal (𝓞 K)⁰ K) *
              (((p.unitOfPrime K ^ (-k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) *
                ((p.unitOfPrime K ^ k : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                  FractionalIdeal (𝓞 K)⁰ K)) := by ring
      _ = (I : FractionalIdeal (𝓞 K)⁰ K) * 1 := by
            rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      _ = (I : FractionalIdeal (𝓞 K)⁰ K) := mul_one _
  rwa [hL, hR] at hmul

lemma HermitianLattice.exists_nonzero_smul_mem_lattice (E : HermitianLattice K V) (v : V) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • v ∈ E.lattice := by
  have hv_span : v ∈ Submodule.span K (E.lattice : Set V) :=
    E.isLattice.span_eq_top ▸ Submodule.mem_top
  induction hv_span using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨d₁, hd₁, ha'⟩ := ha
    obtain ⟨d₂, hd₂, hb'⟩ := hb
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [smul_add]
    exact Submodule.add_mem _ (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ ha')
      (by rw [mul_smul]; exact Submodule.smul_mem _ _ hb')
  | smul k a _ ha =>
    obtain ⟨d, hd, ha'⟩ := ha
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ k
    dsimp only at hrs
    have hs0 : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hk : algebraMap (𝓞 K) K (s : 𝓞 K) * k = algebraMap (𝓞 K) K r := by
      rw [← hrs, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
      exact FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hs0
    refine ⟨(s : 𝓞 K) * d, mul_ne_zero hs0 hd, ?_⟩
    have hsm : ((s : 𝓞 K) * d) • (k • a) = r • (d • a) := by
      calc
        ((s : 𝓞 K) * d) • (k • a)
            = (algebraMap (𝓞 K) K d * (algebraMap (𝓞 K) K (s : 𝓞 K) * k)) • a := by
              rw [← algebraMap_smul K ((s : 𝓞 K) * d), map_mul, smul_smul]; congr 1; ring
        _ = (d * r) • a := by rw [hk, ← map_mul, algebraMap_smul]
        _ = r • (d • a) := by rw [mul_comm, mul_smul]
    rw [hsm]
    exact Submodule.smul_mem _ r ha'

/-- The $\mathfrak{p}$-adic filtration on $V$ attached to `E : HermitianLattice K V`:
$v \in \mathfrak{p}^n \Lambda_{\mathfrak{p}}$ iff there exists $s \in \mathcal{O}_K \setminus
\mathfrak{p}$ with $s v \in \mathfrak{p}^n \Lambda$. -/
def HermitianLattice.memFinFiltration (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) (v : V) : Prop :=
  ∃ s : 𝓞 K, s ∉ p.asIdeal ∧
    s • v ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice

lemma HermitianLattice.memFinFiltration_iff (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) (v : V) :
    E.memFinFiltration p n v ↔
      ∃ s : 𝓞 K, s ∉ p.asIdeal ∧
        s • v ∈ ((p.unitOfPrime K ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice := by
  unfold memFinFiltration; rfl

lemma HermitianLattice.memFinFiltration_zero (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) : E.memFinFiltration p n 0 :=
  ⟨1, p.isPrime.one_notMem, by rw [smul_zero]; exact Submodule.zero_mem _⟩

lemma HermitianLattice.memFinFiltration_neg (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) (v : V) :
    E.memFinFiltration p n (-v) ↔ E.memFinFiltration p n v := by
  constructor <;> rintro ⟨s, hs, hmem⟩ <;> refine ⟨s, hs, ?_⟩
  · simpa [smul_neg] using Submodule.neg_mem _ hmem
  · rw [smul_neg]; exact Submodule.neg_mem _ hmem

lemma HermitianLattice.memFinFiltration_add (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) {u v : V}
    (hu : E.memFinFiltration p n u) (hv : E.memFinFiltration p n v) :
    E.memFinFiltration p n (u + v) := by
  obtain ⟨s₁, hs₁, hmu⟩ := hu
  obtain ⟨s₂, hs₂, hmv⟩ := hv
  refine ⟨s₁ * s₂, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim hs₁ hs₂, ?_⟩
  rw [smul_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ s₂ hmu
  · rw [mul_smul]; exact Submodule.smul_mem _ s₁ hmv

lemma HermitianLattice.memFinFiltration_mono (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {m n : ℤ} (hmn : m ≤ n) {v : V}
    (hv : E.memFinFiltration p n v) : E.memFinFiltration p m v := by
  obtain ⟨s, hs, hmem⟩ := hv
  refine ⟨s, hs, coeToSubmodule_smul_mono_left ?_ E.lattice hmem⟩
  apply le_of_forall_count_le
  intro q
  rw [count_unitOfPrime_zpow, count_unitOfPrime_zpow]
  split_ifs
  · exact hmn
  · exact le_rfl

lemma HermitianLattice.exists_memFinFiltration (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : ∃ n : ℤ, E.memFinFiltration p n v := by
  obtain ⟨d, hd, hdv⟩ := E.exists_nonzero_smul_mem_lattice v
  let m : ℤ := FractionalIdeal.count K p
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d))
  have hd_abv_eq : HeightOneSpectrum.adicAbv K p ((algebraMap (𝓞 K) K d)⁻¹) =
      (p.asIdeal.absNorm : ℝ) ^ m := by
    rw [map_inv₀, adicAbv_eq_absNorm_zpow_neg_count p
      (FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd), ← zpow_neg, neg_neg]
  obtain ⟨t, ht_notMem, htd⟩ :=
    (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p (-m)
      ((algebraMap (𝓞 K) K d)⁻¹)).mp (by rw [hd_abv_eq, neg_neg])
  refine ⟨-m, t, ht_notMem, ?_⟩
  have heq : t • v = (algebraMap (𝓞 K) K t * (algebraMap (𝓞 K) K d)⁻¹) • (d • v) := by
    rw [← algebraMap_smul K t v, ← algebraMap_smul K d v, smul_smul, mul_assoc,
      inv_mul_cancel₀ (FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd), mul_one]
  rw [heq]
  exact Submodule.smul_mem_smul htd hdv

lemma HermitianLattice.exists_not_memFinFiltration_of_ne_zero (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {v : V} (hv : v ≠ 0) :
    ∃ n : ℤ, ¬ E.memFinFiltration p n v := by
  have : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hdual_ex : ∃ f : Module.Dual K V, f ∈ E.dual.lattice ∧ f v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have htop : (⊤ : Submodule K (Module.Dual K V)) ≤ LinearMap.ker (LinearMap.applyₗ v) := by
      rw [← E.dual.isLattice.span_eq_top, Submodule.span_le]
      exact fun f hf ↦ hnone f hf
    have h0 : ∀ f : Module.Dual K V, f v = 0 := fun f ↦ htop (Submodule.mem_top)
    exact hv ((Module.evalEquiv K V).injective (LinearMap.ext fun f ↦ by simp [h0 f]))
  obtain ⟨f, hfE, hfv⟩ := hdual_ex
  let m : ℤ := FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ (f v))
  refine ⟨m + 1, ?_⟩
  rintro ⟨s, hs, hmem⟩
  have hfv_mem : (algebraMap (𝓞 K) K s) * f v ∈
      ((p.unitOfPrime K ^ (m + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    have hf_sub : ∀ w ∈ ((p.unitOfPrime K ^ (m + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice,
        f w ∈ ((p.unitOfPrime K ^ (m + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := fun w hw ↦ by
      refine Submodule.smul_induction_on hw (fun r hr u hu ↦ ?_) (fun a b ha hb ↦ ?_)
      · rw [map_smul]
        obtain ⟨k, hk⟩ := (E.mem_dual_lattice f).mp hfE u hu
        rw [← hk, smul_eq_mul, mul_comm, ← Algebra.smul_def k r]
        exact Submodule.smul_mem _ k hr
      · rw [map_add]; exact Submodule.add_mem _ ha hb
    have h1 := hf_sub _ hmem
    rwa [← algebraMap_smul K s, map_smul, smul_eq_mul] at h1
  have habv_le := (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p (m + 1) (f v)).mpr
    ⟨s, hs, hfv_mem⟩
  rw [adicAbv_eq_absNorm_zpow_neg_count p hfv] at habv_le
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have hle_zpow := (zpow_le_zpow_iff_right₀ h1lt).mp habv_le
  have hle' : -m ≤ -(m + 1) := hle_zpow
  omega

/-- Canonical $\mathfrak{p}$-adic ultrametric lattice gauge on $V$ attached to
`E : HermitianLattice K V` at `p : HeightOneSpectrum (𝓞 K)`. -/
noncomputable def HermitianLattice.finitePlaceNorm (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : ℝ :=
  by
    classical
    exact if hv : v = 0 then 0 else
      (p.asIdeal.absNorm : ℝ) ^ (-sSup {n : ℤ | E.memFinFiltration p n v})

private lemma finitePlaceNorm_of_ne_zero (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {v : V} (hv : v ≠ 0) :
    E.finitePlaceNorm p v =
      (p.asIdeal.absNorm : ℝ) ^ (-sSup {n : ℤ | E.memFinFiltration p n v}) := by
  unfold HermitianLattice.finitePlaceNorm
  simp [hv]

@[simp]
lemma HermitianLattice.finitePlaceNorm_zero (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) : E.finitePlaceNorm p 0 = 0 := by
  unfold finitePlaceNorm; simp

lemma HermitianLattice.finitePlaceNorm_nonneg (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : 0 ≤ E.finitePlaceNorm p v := by
  unfold finitePlaceNorm
  split_ifs
  · exact le_rfl
  · positivity

lemma HermitianLattice.finitePlaceNorm_eq_zero_iff (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) : E.finitePlaceNorm p v = 0 ↔ v = 0 := by
  unfold finitePlaceNorm
  split_ifs with hv
  · simp [hv]
  · refine ⟨fun h ↦ absurd h (ne_of_gt ?_), fun h ↦ absurd h hv⟩
    have hpos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt (HeightOneSpectrum.one_lt_absNorm p)
    exact zpow_pos hpos _

private lemma finitePlaceNorm_set_bddAbove (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {v : V} (hv : v ≠ 0) :
    BddAbove {n : ℤ | E.memFinFiltration p n v} := by
  obtain ⟨N, hN⟩ := E.exists_not_memFinFiltration_of_ne_zero p hv
  refine ⟨N - 1, fun m hm ↦ ?_⟩
  by_contra hmgt
  push Not at hmgt
  exact hN (E.memFinFiltration_mono p (by omega) hm)

private lemma memFinFiltration_sSup (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {v : V} (hv : v ≠ 0) :
    E.memFinFiltration p (sSup {n : ℤ | E.memFinFiltration p n v}) v := by
  obtain ⟨n₀, hn₀⟩ := E.exists_memFinFiltration p v
  exact Int.csSup_mem ⟨n₀, hn₀⟩ (finitePlaceNorm_set_bddAbove E p hv)

/-- Filtration-gauge equivalence: `v` lies at filtration level `n` iff its `p`-adic norm is at
most `N(p)^(-n)`. -/
theorem HermitianLattice.memFinFiltration_iff_finitePlaceNorm_le (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (n : ℤ) (v : V) :
    E.memFinFiltration p n v ↔ E.finitePlaceNorm p v ≤ (p.asIdeal.absNorm : ℝ) ^ (-n) := by
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  by_cases hv : v = 0
  · subst hv
    simp [E.memFinFiltration_zero p n, E.finitePlaceNorm_zero p, (zpow_pos habs_pos _).le]
  · rw [finitePlaceNorm_of_ne_zero E p hv, zpow_le_zpow_iff_right₀ h1lt, neg_le_neg_iff]
    constructor
    · intro hn
      exact le_csSup (finitePlaceNorm_set_bddAbove E p hv) hn
    · intro hle
      exact E.memFinFiltration_mono p hle (memFinFiltration_sSup E p hv)

lemma HermitianLattice.finitePlaceNorm_neg (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (v : V) :
    E.finitePlaceNorm p (-v) = E.finitePlaceNorm p v := by
  by_cases hv : v = 0
  · subst hv; simp [E.finitePlaceNorm_zero]
  · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    rw [finitePlaceNorm_of_ne_zero E p hv, finitePlaceNorm_of_ne_zero E p hnv]
    have hset : {n : ℤ | E.memFinFiltration p n (-v)} = {n : ℤ | E.memFinFiltration p n v} :=
      Set.ext fun n ↦ E.memFinFiltration_neg p n v
    rw [hset]

/-- Ultrametric triangle inequality for `finitePlaceNorm` at every finite place `p`. -/
theorem HermitianLattice.finitePlaceNorm_add_le_max (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (u v : V) :
    E.finitePlaceNorm p (u + v) ≤ max (E.finitePlaceNorm p u) (E.finitePlaceNorm p v) := by
  by_cases huv : u + v = 0
  · rw [huv, E.finitePlaceNorm_zero]
    exact le_max_of_le_left (E.finitePlaceNorm_nonneg p u)
  by_cases hu : u = 0
  · subst hu; rw [zero_add, E.finitePlaceNorm_zero]; exact le_max_right _ _
  by_cases hv : v = 0
  · subst hv; rw [add_zero, E.finitePlaceNorm_zero]; exact le_max_left _ _
  let nu := sSup {n : ℤ | E.memFinFiltration p n u}
  let nv := sSup {n : ℤ | E.memFinFiltration p n v}
  let m := min nu nv
  have hmu : E.memFinFiltration p m u :=
    E.memFinFiltration_mono p (min_le_left _ _) (memFinFiltration_sSup E p hu)
  have hmv : E.memFinFiltration p m v :=
    E.memFinFiltration_mono p (min_le_right _ _) (memFinFiltration_sSup E p hv)
  have hsum : E.finitePlaceNorm p (u + v) ≤ (p.asIdeal.absNorm : ℝ) ^ (-m) :=
    (E.memFinFiltration_iff_finitePlaceNorm_le p m (u + v)).mp
      (E.memFinFiltration_add p m hmu hmv)
  refine hsum.trans ?_
  rcases min_cases nu nv with ⟨hm, _⟩ | ⟨hm, _⟩
  · refine le_max_of_le_left ?_
    rw [finitePlaceNorm_of_ne_zero E p hu]
    dsimp only [m]; rw [hm]
  · refine le_max_of_le_right ?_
    rw [finitePlaceNorm_of_ne_zero E p hv]
    dsimp only [m]; rw [hm]

/-- Scalar homogeneity of `finitePlaceNorm` with respect to `HeightOneSpectrum.adicAbv K p`. -/
theorem HermitianLattice.finitePlaceNorm_smul (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) (a : K) (v : V) :
    E.finitePlaceNorm p (a • v) = HeightOneSpectrum.adicAbv K p a * E.finitePlaceNorm p v := by
  by_cases ha : a = 0
  · subst ha; simp [E.finitePlaceNorm_zero]
  by_cases hv : v = 0
  · subst hv; simp [E.finitePlaceNorm_zero]
  have hav : a • v ≠ 0 := smul_ne_zero ha hv
  let ka : ℤ := FractionalIdeal.count K p (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)
  have ha_abv : HeightOneSpectrum.adicAbv K p a = (p.asIdeal.absNorm : ℝ) ^ (-ka) :=
    adicAbv_eq_absNorm_zpow_neg_count p ha
  have hfilt : ∀ n : ℤ, E.memFinFiltration p (n + ka) (a • v) ↔ E.memFinFiltration p n v := by
    intro n
    constructor
    · intro ⟨s, hs, hmem⟩
      obtain ⟨t, ht, ht_mem⟩ := (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p (-ka) a⁻¹).mp
        (by rw [map_inv₀, ha_abv, ← zpow_neg, neg_neg])
      refine ⟨t * s, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim ht hs, ?_⟩
      have heq : (t * s) • v = (algebraMap (𝓞 K) K t * a⁻¹) • (s • (a • v)) := by
        rw [← algebraMap_smul K (t * s) v, ← algebraMap_smul K s (a • v), map_mul,
          smul_smul, smul_smul]
        congr 1; field_simp [ha]
      rw [heq]
      have hsub := Submodule.smul_mem_smul ht_mem hmem
      rw [← coeToSubmodule_smul_mul, ← Units.val_mul] at hsub
      have hpow : p.unitOfPrime K ^ (-ka) * p.unitOfPrime K ^ (n + ka) = p.unitOfPrime K ^ n := by
        rw [← zpow_add]; congr 1; ring
      rwa [hpow] at hsub
    · intro ⟨s, hs, hmem⟩
      obtain ⟨t, ht, ht_mem⟩ := (adicAbv_le_zpow_iff_exists_notMem_mul_mem_primeZPow p ka a).mp
        (by rw [ha_abv])
      refine ⟨t * s, fun hmul ↦ (p.isPrime.mem_or_mem hmul).elim ht hs, ?_⟩
      have heq : (t * s) • (a • v) = (algebraMap (𝓞 K) K t * a) • (s • v) := by
        rw [← algebraMap_smul K (t * s), ← algebraMap_smul K s, map_mul, smul_smul, smul_smul]
        congr 1; ring
      rw [heq]
      have hsub := Submodule.smul_mem_smul ht_mem hmem
      rw [← coeToSubmodule_smul_mul, ← Units.val_mul] at hsub
      have hpow : p.unitOfPrime K ^ ka * p.unitOfPrime K ^ n = p.unitOfPrime K ^ (n + ka) := by
        rw [← zpow_add]; congr 1; ring
      rwa [hpow] at hsub
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  let n₀ := sSup {n : ℤ | E.memFinFiltration p n v}
  have hn₀_mem : E.memFinFiltration p n₀ v := memFinFiltration_sSup E p hv
  have hav_mem : E.memFinFiltration p (n₀ + ka) (a • v) := (hfilt n₀).mpr hn₀_mem
  have hav_not : ¬ E.memFinFiltration p (n₀ + 1 + ka) (a • v) := by
    intro h
    have h' := (hfilt (n₀ + 1)).mp h
    have hle := le_csSup (finitePlaceNorm_set_bddAbove E p hv) h'
    omega
  have hle1 : E.finitePlaceNorm p (a • v) ≤ (p.asIdeal.absNorm : ℝ) ^ (-(n₀ + ka)) :=
    (E.memFinFiltration_iff_finitePlaceNorm_le p (n₀ + ka) (a • v)).mp hav_mem
  have hgt1 : (p.asIdeal.absNorm : ℝ) ^ (-(n₀ + 1 + ka)) < E.finitePlaceNorm p (a • v) := by
    by_contra hle
    push Not at hle
    exact hav_not ((E.memFinFiltration_iff_finitePlaceNorm_le p (n₀ + 1 + ka) (a • v)).mpr hle)
  rw [finitePlaceNorm_of_ne_zero E p hav] at hle1 hgt1 ⊢
  rw [finitePlaceNorm_of_ne_zero E p hv, ha_abv, ← zpow_add₀ habs_pos.ne']
  rw [zpow_le_zpow_iff_right₀ h1lt, neg_le_neg_iff] at hle1
  rw [zpow_lt_zpow_iff_right₀ h1lt, neg_lt_neg_iff] at hgt1
  have hsup_eq : sSup {n : ℤ | E.memFinFiltration p n (a • v)} = n₀ + ka := by omega
  rw [hsup_eq]; congr 1; ring

/-- Lattice-value quantization: for `v ≠ 0`, `E.finitePlaceNorm p v` lies in `N(p) ^ ℤ`. -/
theorem HermitianLattice.finitePlaceNorm_isLatticeValue (E : HermitianLattice K V)
    (p : HeightOneSpectrum (𝓞 K)) {v : V} (hv : v ≠ 0) :
    ∃ n : ℤ, E.finitePlaceNorm p v = (p.asIdeal.absNorm : ℝ) ^ (-n) :=
  ⟨_, finitePlaceNorm_of_ne_zero E p hv⟩

/-- Local-to-global Dedekind lattice reconstruction:
$v \in \Lambda$ if and only if $\lVert v \rVert_{\mathfrak{p}} \le 1$ at every prime ideal
$\mathfrak{p} \in \mathrm{Spec}\, \mathcal{O}_K$. -/
theorem HermitianLattice.mem_lattice_iff_forall_finitePlaceNorm_le_one
    (E : HermitianLattice K V) (v : V) :
    v ∈ E.lattice ↔ ∀ p : HeightOneSpectrum (𝓞 K), E.finitePlaceNorm p v ≤ 1 := by
  constructor
  · intro hv p
    have hfilt : E.memFinFiltration p 0 v :=
      ⟨1, p.isPrime.one_notMem, by
        rw [one_smul, zpow_zero, Units.val_one, coeToSubmodule_smul_one]
        exact hv⟩
    have hle := (E.memFinFiltration_iff_finitePlaceNorm_le p 0 v).mp hfilt
    simpa using hle
  · intro hle
    let J : Ideal (𝓞 K) :=
      { carrier := {a : 𝓞 K | a • v ∈ E.lattice}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) • v ∈ E.lattice
          rw [add_smul]; exact Submodule.add_mem _ ha hb
        smul_mem' := fun c x hx ↦ by
          change (c * x) • v ∈ E.lattice
          rw [mul_smul]
          exact Submodule.smul_mem _ c hx }
    have hJ_top : J = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hne
      have hM_ne_bot : M ≠ ⊥ := by
        intro hbot
        rw [hbot] at hJM
        obtain ⟨d, hd, hdv⟩ := E.exists_nonzero_smul_mem_lattice v
        exact hd (hJM hdv)
      let p : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne_bot⟩
      have hfilt : E.memFinFiltration p 0 v :=
        (E.memFinFiltration_iff_finitePlaceNorm_le p 0 v).mpr (by simpa using hle p)
      obtain ⟨s, hs, hsmem⟩ := hfilt
      rw [zpow_zero, Units.val_one, coeToSubmodule_smul_one] at hsmem
      exact hs (hJM hsmem)
    have h1 : (1 : 𝓞 K) ∈ J := hJ_top ▸ Submodule.mem_top
    simpa [J] using h1

/-- Cofinite integrality: every vector `v : V` satisfies `E.finitePlaceNorm p v ≤ 1` at all
but finitely many height-one prime ideals `p`. -/
theorem HermitianLattice.eventually_finitePlaceNorm_le_one (E : HermitianLattice K V) (v : V) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, E.finitePlaceNorm p v ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp [E.finitePlaceNorm_zero]
  obtain ⟨d, hd, hdv⟩ := E.exists_nonzero_smul_mem_lattice v
  have hfin := FractionalIdeal.finite_factors
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d))
  filter_upwards [hfin] with p hp0
  have hd_abv : HeightOneSpectrum.adicAbv K p (algebraMap (𝓞 K) K d) = 1 := by
    rw [adicAbv_eq_absNorm_zpow_neg_count p
      (FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne hd), hp0, neg_zero, zpow_zero]
  have hle := (E.mem_lattice_iff_forall_finitePlaceNorm_le_one (d • v)).mp hdv p
  rw [← algebraMap_smul K d v, E.finitePlaceNorm_smul, hd_abv, one_mul] at hle
  exact hle

/-- Monotonicity of `finitePlaceNorm` under inclusion of $\mathfrak{p}$-adic filtrations. -/
lemma HermitianLattice.finitePlaceNorm_le_of_memFinFiltration_imp {V₂ : Type*}
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V) (E₂ : HermitianLattice K V₂)
    (p : HeightOneSpectrum (𝓞 K)) {v₁ : V} {v₂ : V₂}
    (h : ∀ n : ℤ, E₁.memFinFiltration p n v₁ → E₂.memFinFiltration p n v₂) :
    E₂.finitePlaceNorm p v₂ ≤ E₁.finitePlaceNorm p v₁ := by
  by_cases hv₂ : v₂ = 0
  · rw [hv₂, E₂.finitePlaceNorm_zero]
    exact E₁.finitePlaceNorm_nonneg p v₁
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨N, hN⟩ := E₂.exists_not_memFinFiltration_of_ne_zero p hv₂
    exact hN (h N (E₁.memFinFiltration_zero p N))
  let n₁ := sSup {n : ℤ | E₁.memFinFiltration p n v₁}
  have hn₁ : E₁.memFinFiltration p n₁ v₁ := memFinFiltration_sSup E₁ p hv₁
  have hn₂ : E₂.memFinFiltration p n₁ v₂ := h n₁ hn₁
  calc
    E₂.finitePlaceNorm p v₂ ≤ (p.asIdeal.absNorm : ℝ) ^ (-n₁) :=
      (E₂.memFinFiltration_iff_finitePlaceNorm_le p n₁ v₂).mp hn₂
    _ = E₁.finitePlaceNorm p v₁ := (finitePlaceNorm_of_ne_zero E₁ p hv₁).symm

/-- Equality of `finitePlaceNorm` from coincidence of $\mathfrak{p}$-adic filtrations. -/
lemma HermitianLattice.finitePlaceNorm_eq_of_memFinFiltration_iff {V₂ : Type*}
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V) (E₂ : HermitianLattice K V₂)
    (p : HeightOneSpectrum (𝓞 K)) {v₁ : V} {v₂ : V₂}
    (h : ∀ n : ℤ, E₁.memFinFiltration p n v₁ ↔ E₂.memFinFiltration p n v₂) :
    E₁.finitePlaceNorm p v₁ = E₂.finitePlaceNorm p v₂ :=
  le_antisymm
    (E₂.finitePlaceNorm_le_of_memFinFiltration_imp E₁ p fun n hn ↦ (h n).mpr hn)
    (E₁.finitePlaceNorm_le_of_memFinFiltration_imp E₂ p fun n hn ↦ (h n).mp hn)

/-- Scaling of `finitePlaceNorm` by `N(p)^(-k)` under an integer filtration shift `n + k`. -/
lemma HermitianLattice.finitePlaceNorm_eq_zpow_mul_of_shift {V₂ : Type*}
    [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]
    (E₁ : HermitianLattice K V) (E₂ : HermitianLattice K V₂)
    (p : HeightOneSpectrum (𝓞 K)) (k : ℤ) {v₁ : V} {v₂ : V₂}
    (h : ∀ n : ℤ, E₁.memFinFiltration p (n + k) v₁ ↔ E₂.memFinFiltration p n v₂) :
    E₁.finitePlaceNorm p v₁ = (p.asIdeal.absNorm : ℝ) ^ (-k) * E₂.finitePlaceNorm p v₂ := by
  have h1lt : (1 : ℝ) < (p.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm p
  have habs_pos : (0 : ℝ) < (p.asIdeal.absNorm : ℝ) := by linarith
  by_cases hv₂ : v₂ = 0
  · subst hv₂
    have hv₁ : v₁ = 0 := by
      by_contra hne
      obtain ⟨N, hN⟩ := E₁.exists_not_memFinFiltration_of_ne_zero p hne
      exact hN ((h (N - k)).mpr (E₂.memFinFiltration_zero p (N - k)) |> fun hm ↦
        by simpa [sub_add_cancel] using hm)
    simp [hv₁, E₁.finitePlaceNorm_zero, E₂.finitePlaceNorm_zero]
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨N, hN⟩ := E₂.exists_not_memFinFiltration_of_ne_zero p hv₂
    exact hN ((h N).mp (E₁.memFinFiltration_zero p (N + k)))
  let n₂ := sSup {n : ℤ | E₂.memFinFiltration p n v₂}
  have hn₂_mem : E₂.memFinFiltration p n₂ v₂ := memFinFiltration_sSup E₂ p hv₂
  have hn₁_mem : E₁.memFinFiltration p (n₂ + k) v₁ := (h n₂).mpr hn₂_mem
  have hn₁_not : ¬ E₁.memFinFiltration p (n₂ + 1 + k) v₁ := by
    intro hm
    have hm' := (h (n₂ + 1)).mp hm
    have hle := le_csSup (finitePlaceNorm_set_bddAbove E₂ p hv₂) hm'
    omega
  have hle1 : E₁.finitePlaceNorm p v₁ ≤ (p.asIdeal.absNorm : ℝ) ^ (-(n₂ + k)) :=
    (E₁.memFinFiltration_iff_finitePlaceNorm_le p (n₂ + k) v₁).mp hn₁_mem
  have hgt1 : (p.asIdeal.absNorm : ℝ) ^ (-(n₂ + 1 + k)) < E₁.finitePlaceNorm p v₁ := by
    by_contra hle
    push Not at hle
    exact hn₁_not ((E₁.memFinFiltration_iff_finitePlaceNorm_le p (n₂ + 1 + k) v₁).mpr hle)
  rw [finitePlaceNorm_of_ne_zero E₁ p hv₁] at hle1 hgt1 ⊢
  rw [finitePlaceNorm_of_ne_zero E₂ p hv₂, ← zpow_add₀ habs_pos.ne']
  rw [zpow_le_zpow_iff_right₀ h1lt, neg_le_neg_iff] at hle1
  rw [zpow_lt_zpow_iff_right₀ h1lt, neg_lt_neg_iff] at hgt1
  have hsup_eq : sSup {n : ℤ | E₁.memFinFiltration p n v₁} = n₂ + k := by omega
  rw [hsup_eq]; congr 1; ring

end FinitePlaceGauge

end PaperLib.AlgebraicGeometry.Hermitian
