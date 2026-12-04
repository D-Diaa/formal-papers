module

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic
public import PaperLib.RingTheory.WeylAlgebra.DualSpectralComplex
public import TauCeti.RingTheory.GlobalDimension

import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Global Dimension of the Weyl Algebra, Holonomic Purity, and Bernstein Duality

Establishes Roos's theorem on the left global dimension of the Weyl algebra `WeylAlgebra K σ`
over a characteristic-zero field `K` and finite index set `σ`, Roos–Bernstein holonomic purity
(`Ext^j(M, A) = 0` for `j ≠ Fintype.card σ`), dual holonomicity, and Bernstein homological
biduality `M ≃ₗ[A] Ext^n(Ext^n(M, A), A)` under standard Lean axioms.

## Main results

* `PaperLib.WeylAlgebra.exists_goodFiltration_ext_bound_of_finite`: existence of an
  `A`-equivariant good exhaustive Bernstein filtration on `Ext^j(N, A)` with step dimension bounded
  by `B * (k + 1) ^ (2 * Fintype.card σ - j)`.
* `PaperLib.WeylAlgebra.subsingleton_ext_of_moduleFinite_of_gt`: `Ext^j(N, A) = 0` for finitely
  generated `N` and `j > Fintype.card σ`.
* `PaperLib.WeylAlgebra.hasProjectiveDimensionLE_of_moduleFinite`: every finitely generated left
  `WeylAlgebra K σ`-module has projective dimension at most `Fintype.card σ`.
* `PaperLib.WeylAlgebra.globalDimension_weylAlgebra_le`: `gl.dim (WeylAlgebra K σ) ≤ card σ`.
* `PaperLib.WeylAlgebra.subsingleton_ext_of_isHolonomic_of_ne`: Roos–Bernstein holonomic purity
  `Ext^j(M, A) = 0` for all `j ≠ Fintype.card σ`.
* `PaperLib.WeylAlgebra.isHolonomic_of_extEquiv`: holonomicity of the dual module `Ext^n(M, A)`.
* `PaperLib.WeylAlgebra.bernstein_duality_of_extEquiv`: Bernstein biduality `M ≃ₗ[A] DD` together
  with purity and dual holonomicity.

## References

* Jan-Erik Roos, *Détermination de la dimension homologique globale des algèbres de Weyl*,
  C. R. Acad. Sci. Paris 274 (1972), A23–A26.
* Jan-Erik Björk, *Rings of Differential Operators*, North-Holland Mathematical Library 21,
  North-Holland, 1979, Chapter 2, Theorem 7.10.
* Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and
  Representation Theory*, Progress in Mathematics, Birkhäuser, 2008, Theorem 2.6.7.
-/

public section

universe u

namespace PaperLib.WeylAlgebra

open _root_.WeylAlgebra _root_.Algebra.Filtration PaperLib.Algebra.Filtration
  PaperLib.MvPolynomial CategoryTheory

/-! ### Section 1: Good Filtration Growth Bound, Ext Vanishing above `n`, and Global Dimension -/

section GlobalDimension

private lemma module_support_eq_of_linearEquiv {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    (e : M₁ ≃ₗ[R] M₂) : Module.support R M₁ = Module.support R M₂ := by
  have hann : Module.annihilator R M₁ = Module.annihilator R M₂ := le_antisymm
    (fun _ hr ↦ Module.mem_annihilator.mpr fun y ↦ let ⟨x, hx⟩ := e.surjective y
      hx ▸ by rw [← map_smul, Module.mem_annihilator.mp hr x, map_zero])
    (fun _ hr ↦ Module.mem_annihilator.mpr fun x ↦ e.injective
      (by rw [map_smul, Module.mem_annihilator.mp hr (e x), map_zero]))
  rw [Module.support_eq_zeroLocus, hann, ← Module.support_eq_zeroLocus]

private lemma dualProjDiff_comp {K σ N : Type u} [Field K] [Fintype σ] [AddCommGroup N]
    [Module K N] [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    {Γ : ℕ → Submodule K N} [IsModuleFiltration (bernsteinFiltration K σ)
      (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
    (P : StrictBernsteinFreeResolution K σ Γ) (m : ℕ)
    (φ : WeylDualHom K σ ((toFiniteProjResolution P).obj m)) :
    dualProjDiff (toFiniteProjResolution P) (m + 1)
      (dualProjDiff (toFiniteProjResolution P) m φ) = 0 := by
  ext x; change φ.toLinearMap (P.diff m (P.diff (m + 1) x)) = 0
  rw [(P.exact_succ m _).mpr ⟨x, rfl⟩]; exact map_zero _

/-- For any finitely generated left `WeylAlgebra K σ`-module `N` and `j : ℕ`, `Ext^j(N, A)` admits
an `A`-equivariant good exhaustive Bernstein filtration with step dimension bounded by
`B * (k + 1) ^ (2 * Fintype.card σ - j)`. -/
theorem exists_goodFiltration_ext_bound_of_finite {K σ N : Type u} [Field K] [CharZero K]
    [Fintype σ] [AddCommGroup N] [Module (WeylAlgebra K σ) N]
    [Module.Finite (WeylAlgebra K σ) N] (j : ℕ) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : Module (WeylAlgebra K σ) E)
      (_ : IsScalarTower K (WeylAlgebra K σ) E)
      (eE : E ≃+ Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) N)
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j)
      (Γ_E : ℕ → Submodule K E) (_ : IsBernsteinFiltration K σ Γ_E)
      (_ : (⨆ k : ℕ, Γ_E k) = ⊤) (_ : ∀ k : ℕ, Module.Finite K (Γ_E k)) (B : ℕ),
      (∀ (w : WeylAlgebra K σ) (x : E), eE (w • x) =
        (eE x).comp (Abelian.Ext.mk₀ (rightTransposeEndHom K σ w)) (add_zero j)) ∧
      (∀ k : ℕ, Module.finrank K (Γ_E k) ≤ B * (k + 1) ^ (2 * Fintype.card σ - j)) := by
  classical
  let A := WeylAlgebra K σ; let G := MvPolynomial (σ ⊕ σ) K
  let _ : Module K N := Module.compHom N (algebraMap K A)
  let _ : IsScalarTower K A N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := N)
  let Γ := stdModuleFiltration (bernsteinFiltration K σ) s
  have hgood := isGoodModuleFiltration_stdModuleFiltration (bernsteinFiltration K σ) hs
  obtain ⟨P⟩ := exists_strictBernsteinFreeResolution K σ Γ hgood
  let _ := instGradedSMulCochainHFiltration (F := bernsteinFiltration K σ)
    (dualFiltration P) (dualProjDiff (toFiniteProjResolution P)) j
  have hΓE_mod := instIsModuleFiltrationCochainHFiltration (F := bernsteinFiltration K σ)
    (dualFiltration P) (dualProjDiff (toFiniteProjResolution P)) j
  have hΓE : IsBernsteinFiltration K σ
      (cochainHFiltration (dualFiltration P) (dualProjDiff (toFiniteProjResolution P)) j) :=
    (isBernsteinFiltration_iff K σ _).mpr
      ⟨hΓE_mod.mono, fun _ _ _ ha _ hm ↦ SetLike.GradedSMul.smul_mem ha hm⟩
  have htop : (⨆ k : ℕ, cochainHFiltration (dualFiltration P)
      (dualProjDiff (toFiniteProjResolution P)) j k) = ⊤ := (isExhaustiveModule_def _).mp
    (instIsExhaustiveModuleCochainHFiltration
      (dualFiltration P) (dualProjDiff (toFiniteProjResolution P)) j)
  have _ : Module.Finite G (GradedAssocMod K σ Γ) := instModuleFiniteGradedAssocMod K σ Γ hgood
  have _ : Module.Finite G (Abelian.Ext.{u} (ModuleCat.of G (GradedAssocMod K σ Γ))
      (ModuleCat.of G G) j) := MvPolynomial.moduleFinite_ext_of_finite _ _ j
  have _ : Module.Finite G (gradedDualH P j) := Module.Finite.equiv (gradedDualHEquivExt P j).symm
  obtain ⟨B, hB⟩ := MvPolynomial.exists_finrank_sum_le_of_supportDim_le (τ := σ ⊕ σ)
    (gradedDualHPiece P j) (-(dualMaxShift P : ℤ)) (d := 2 * Fintype.card σ - j)
    (fun _ hc ↦ gradedDualHPiece_of_lt_neg_maxShift P j hc) fun p hp ↦ by
      have hsupp := (MvPolynomial.supportDim_ext_self_le'
        (ModuleCat.of G (GradedAssocMod K σ Γ)) j).2.1 p
        (module_support_eq_of_linearEquiv (gradedDualHEquivExt P j) ▸ hp)
      rwa [Fintype.card_sum, ← two_mul] at hsupp
  have hres (k : ℕ) := finrank_cochainHFiltration_le_of_bound (dualFiltration P)
    (isGoodModuleFiltration_dualFiltration P) (dualProjDiff (toFiniteProjResolution P))
    (dualProjDiff_comp P) (isFilteredLinearMap_dualProjDiff P) (fun k ↦ (Finset.sum_le_sum
      fun p _ ↦ by rw [(gradedCochainHDualFiltrationEquiv P j p).finrank_eq,
        sub_eq_neg_add]).trans (hB k)) k
  exact ⟨dualProjCochainH (toFiniteProjResolution P) j, inferInstance, inferInstance,
    inferInstance, inferInstance, dualProjCochainHEquivExt (toFiniteProjResolution P) j,
    cochainHFiltration (dualFiltration P) (dualProjDiff (toFiniteProjResolution P)) j, hΓE,
    htop, fun k ↦ (hres k).1, B, dualProjCochainHEquivExt_smul (toFiniteProjResolution P) j,
    fun k ↦ (hres k).2⟩

/-- **Ext vanishing above dimension `n`**: for every finitely generated left
`WeylAlgebra K σ`-module `N` and `j > Fintype.card σ`, `Ext^j(N, WeylAlgebra K σ) = 0`. -/
theorem subsingleton_ext_of_moduleFinite_of_gt {K σ N : Type u} [Field K] [CharZero K]
    [Fintype σ] [AddCommGroup N] [Module (WeylAlgebra K σ) N]
    [Module.Finite (WeylAlgebra K σ) N] {j : ℕ} (hj : Fintype.card σ < j) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) N)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j) := by
  by_cases hj2 : 2 * Fintype.card σ < j
  · have _ := hasProjectiveDimensionLE_two_mul_card (K := K) (σ := σ) (N := N)
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of (WeylAlgebra K σ) N)
      (2 * Fintype.card σ + 1) j hj2 (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ))
  by_contra hns
  obtain ⟨E, _, _, _, _, eE, Γ_E, hΓE, htop, hfin, B, _, hbound⟩ :=
    exists_goodFiltration_ext_bound_of_finite (K := K) (σ := σ) (N := N) j
  have _ : Nontrivial E := eE.toEquiv.nontrivial_congr.mpr (not_subsingleton_iff_nontrivial.mp hns)
  obtain ⟨x, hx0⟩ := exists_ne (0 : E)
  obtain ⟨k₀, hk₀⟩ := (Submodule.mem_iSup_of_directed Γ_E hΓE.mono.directed_le).mp
    (htop ▸ Submodule.mem_top : x ∈ ⨆ k : ℕ, Γ_E k)
  let Γ' : ℕ → Submodule K E := fun k ↦ Γ_E (k + k₀)
  have hΓ' : IsBernsteinFiltration K σ Γ' := (isBernsteinFiltration_iff K σ Γ').mpr
    ⟨fun _ _ h ↦ hΓE.mono (Nat.add_le_add_right h k₀), fun _ _ _ ha _ hm ↦ by
      change _ ∈ Γ_E (_ + k₀); rw [Nat.add_assoc]; exact hΓE.smul_mem ha hm⟩
  have hΓ'0 : Γ' 0 ≠ ⊥ := fun hbot ↦
    hx0 ((Submodule.mem_bot K).mp ((by simpa [Γ'] using hbot : Γ_E k₀ = ⊥) ▸ hk₀))
  have _ (k : ℕ) : Module.Finite K (Γ' k) := hfin (k + k₀)
  obtain ⟨_, hcard⟩ := bernstein_inequality_growth hΓ' hΓ'0
    (C := B * (k₀ + 1) ^ (2 * Fintype.card σ - j)) (d := 2 * Fintype.card σ - j) (k₀ := 0)
    fun k _ ↦ (hbound (k + k₀)).trans (by
      rw [mul_assoc, ← mul_pow]; exact Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by nlinarith) _))
  omega

/-- **Projective dimension at most `n`**: every finitely generated left `WeylAlgebra K σ`-module
has projective dimension at most `Fintype.card σ`. -/
theorem hasProjectiveDimensionLE_of_moduleFinite {K σ N : Type u} [Field K] [CharZero K]
    [Fintype σ] [AddCommGroup N] [Module (WeylAlgebra K σ) N]
    [Module.Finite (WeylAlgebra K σ) N] :
    HasProjectiveDimensionLE (ModuleCat.of (WeylAlgebra K σ) N) (Fintype.card σ) := by
  let A := WeylAlgebra K σ
  have hfree (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] {j : ℕ}
      (hj : Fintype.card σ < j) (r : ℕ) :
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) (ModuleCat.of A (Fin r → A)) j) := by
    induction r with
    | zero =>
      exact TauCeti.subsingleton_ext_of_isZero_right (ModuleCat.of A M)
        (ModuleCat.isZero_iff_subsingleton.mpr inferInstance :
          Limits.IsZero (ModuleCat.of A (Fin 0 → A))) j
    | succ r ihr =>
      let ι : A →ₗ[A] (Fin (r + 1) → A) := LinearMap.single A (fun _ ↦ A) 0
      let π : (Fin (r + 1) → A) →ₗ[A] (Fin r → A) :=
        { toFun := fun v i ↦ v i.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hcomp : π.comp ι = 0 :=
        LinearMap.ext fun _ ↦ funext fun i ↦ by simp [ι, π, Fin.succ_ne_zero]
      let S := ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom π) (ModuleCat.hom_ext hcomp)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S (fun v ↦
        ⟨fun hv ↦ ⟨v 0, funext fun t ↦ by
          refine Fin.cases ?_ (fun i ↦ ?_) t
          · change ι (v 0) 0 = v 0; simp [ι]
          · have hvi : v i.succ = 0 := congrFun hv i
            change ι (v 0) i.succ = v i.succ; rw [hvi]; simp [ι, Fin.succ_ne_zero]⟩,
          fun ⟨a, ha⟩ ↦ ha ▸ LinearMap.congr_fun hcomp a⟩)
        (fun a b hab ↦ by simpa [S, ι] using congrFun hab 0)
        (fun w ↦ ⟨Fin.cases 0 w, funext fun i ↦ by simp [S, π]⟩)
      have _ : Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) S.X₁ j) :=
        subsingleton_ext_of_moduleFinite_of_gt hj
      have _ : Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) S.X₃ j) := ihr
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨x₁, rfl⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x (Subsingleton.elim _ _)
      rw [Subsingleton.elim x₁ 0, Abelian.Ext.zero_comp]
  have hdown : ∀ k ≤ Fintype.card σ, ∀ (L M : Type u) [AddCommGroup L] [Module A L]
      [Module.Finite A L] [AddCommGroup M] [Module A M] [Module.Finite A M] (j : ℕ),
      2 * Fintype.card σ - k < j →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) (ModuleCat.of A L) j) := by
    intro k; induction k with
    | zero =>
      intro _ L M _ _ _ _ _ _ j hj
      have _ := hasProjectiveDimensionLE_two_mul_card (K := K) (σ := σ) (N := M)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of A M)
        (2 * Fintype.card σ + 1) j (Nat.sub_zero (2 * Fintype.card σ) ▸ hj) (ModuleCat.of A L)
    | succ k ih =>
      intro hk L M _ _ _ _ _ _ j hj; obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A L
      let S := f.shortComplexKer; have hS : S.ShortExact := f.shortExact_shortComplexKer hf
      have _ : Module.Finite A (LinearMap.ker f) := inferInstance
      have _ : Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) S.X₁ (j + 1)) :=
        ih (Nat.le_of_succ_le hk) (LinearMap.ker f) M (j + 1) (by omega)
      have _ : Subsingleton (Abelian.Ext.{u} (ModuleCat.of A M) S.X₂ j) := hfree M (by omega) r
      refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨x₂, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y
        (rfl : j + 1 = j + 1) (Subsingleton.elim _ _)
      rw [Subsingleton.elim x₂ 0, Abelian.Ext.zero_comp]
  exact ModuleCat.hasProjectiveDimensionLT_of_subsingleton_ext_finite (ModuleCat.of A N)
    (Fintype.card σ + 1) fun L hL ↦
      let _ := hL; hdown (Fintype.card σ) le_rfl L N (Fintype.card σ + 1) (by omega)

/-- **Left global dimension of the Weyl algebra**: `gl.dim (WeylAlgebra K σ) ≤ Fintype.card σ`. -/
theorem globalDimension_weylAlgebra_le {K σ : Type u} [Field K] [CharZero K] [Fintype σ] :
    TauCeti.globalDimension.{u} (WeylAlgebra K σ) ≤ Fintype.card σ :=
  ((TauCeti.globalDimension_le_tfae (WeylAlgebra K σ) (Fintype.card σ)).out 2 1).mp
    fun (M : ModuleCat.{u} (WeylAlgebra K σ)) (hfin : Module.Finite (WeylAlgebra K σ) M) ↦
      let _ := hfin; hasProjectiveDimensionLE_of_moduleFinite (K := K) (σ := σ) (N := M)

end GlobalDimension

/-! ### Section 2: Roos–Bernstein Holonomic Purity, Dual Holonomicity, and Biduality -/

section HolonomicDuality

/-- **Roos–Bernstein holonomic purity**: if `M` is holonomic over `WeylAlgebra K σ`, then
`Ext^j(M, WeylAlgebra K σ) = 0` for all `j ≠ Fintype.card σ`. -/
theorem subsingleton_ext_of_isHolonomic_of_ne {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) {j : ℕ}
    (hj : j ≠ Fintype.card σ) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) M)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j) := by
  classical
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  by_cases hgt : Fintype.card σ < j
  · exact subsingleton_ext_of_moduleFinite_of_gt hgt
  have hlt : j < Fintype.card σ := lt_of_le_of_ne (Nat.le_of_not_lt hgt) hj
  let A := WeylAlgebra K σ; let G := MvPolynomial (σ ⊕ σ) K
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓB, htop, hΓfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  have _ : SetLike.GradedSMul (bernsteinFiltration K σ) Γ :=
    ⟨fun {_ _ _ _} ha hm ↦ hΓB.smul_mem ha hm⟩
  have _ : IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ) := isModuleFiltration fun _ _ h ↦ hΓB.mono h
  have _ : IsExhaustiveModule Γ := (isExhaustiveModule_def (Γ := Γ)).mpr htop
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let Γ₀ := stdModuleFiltration (bernsteinFiltration K σ) s
  have hgood₀ := isGoodModuleFiltration_stdModuleFiltration (bernsteinFiltration K σ) hs
  obtain ⟨d, hd⟩ := (isModuleFiltrationDominated_iff Γ₀ Γ).mp
    (exists_le_shift_of_isGoodModuleFiltration hgood₀)
  have hfin₀ (m : ℕ) : Module.Finite K (Γ₀ m) := let _ := hΓfin (m + d)
    Module.Finite.of_injective (Submodule.inclusion (hd m)) (Submodule.inclusion_injective _)
  have hsum_bd : ∃ C' k₁ : ℕ, ∀ k ≥ k₁,
      ∑ m ∈ Finset.range (k + 1), Module.finrank K (gradedAssocZPiece K σ Γ₀ (0 + (m : ℤ))) ≤
        C' * (k + 1) ^ Fintype.card σ :=
    ⟨C * (d + 1) ^ Fintype.card σ, k₀, fun k hk ↦ by
      rw [Finset.sum_congr rfl fun (m : ℕ) _ ↦ (LinearEquiv.ofEq _ _
        (congrArg (gradedAssocZPiece K σ Γ₀) (Int.zero_add (m : ℤ)))).finrank_eq,
        finrank_gradedAssocZPiece_sum_eq Γ₀ (moduleMono Γ₀) hfin₀ k]
      refine (Submodule.finrank_mono (hd k)).trans ((hbound (k + d) (by omega)).trans ?_)
      rw [mul_assoc, ← mul_pow]; exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by nlinarith) _)⟩
  have _ : Module.Finite G (GradedAssocMod K σ Γ₀) := instModuleFiniteGradedAssocMod K σ Γ₀ hgood₀
  have hkrull := (MvPolynomial.supportDim_le_of_finrank_sum_le (τ := σ ⊕ σ)
    (gradedAssocZPiece K σ Γ₀) 0 (fun c hc ↦ gradedAssocZPiece_of_neg K σ Γ₀ hc) hsum_bd).1
  have hht : ∀ p ∈ Module.support G (GradedAssocMod K σ Γ₀),
      (Fintype.card σ : ℕ∞) ≤ p.asIdeal.height := fun p hp ↦ by
    have hsum := MvPolynomial.height_add_ringKrullDim_quotient p.asIdeal
    rw [Fintype.card_sum] at hsum; by_contra hlt_ht; push Not at hlt_ht
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (hlt_ht.trans (ENat.natCast_lt_top _)).ne
    rcases eq_or_ne (ringKrullDim (G ⧸ p.asIdeal)) ⊥ with hbot | hnbot
    · rw [hbot, WithBot.add_bot] at hsum; exact WithBot.bot_ne_coe hsum
    · obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hnbot
      have hk_le : k ≤ Fintype.card σ := WithBot.coe_le_coe.mp (hk ▸ hkrull p hp)
      obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp (hk_le.trans_lt (ENat.natCast_lt_top _)).ne
      rw [← hk, ← hq, ← hh, ← WithBot.coe_add, ← ENat.natCast_add] at hsum
      have : h + q = Fintype.card σ + Fintype.card σ := by exact_mod_cast hsum
      have : h < Fintype.card σ := by exact_mod_cast hh ▸ hlt_ht
      have : q ≤ Fintype.card σ := by exact_mod_cast hq ▸ hk_le
      omega
  obtain ⟨P₀⟩ := exists_strictBernsteinFreeResolution K σ Γ₀ hgood₀
  have _ : Subsingleton (gradedDualH P₀ j) :=
    (gradedDualHEquivExt P₀ j).toEquiv.subsingleton_congr.mpr
      (MvPolynomial.subsingleton_ext_self_of_lt_height'
        (ModuleCat.of G (GradedAssocMod K σ Γ₀)) hht hlt)
  exact (dualProjCochainHEquivExt (toFiniteProjResolution P₀) j).toEquiv.subsingleton_congr.mp
    (PaperLib.Algebra.Filtration.subsingleton_cochainH_of_gradedCochainH_subsingleton
      (dualFiltration P₀) (isGoodModuleFiltration_dualFiltration P₀)
      (dualProjDiff (toFiniteProjResolution P₀)) (dualProjDiff_comp P₀)
      (isFilteredLinearMap_dualProjDiff P₀) j fun p ↦
        (gradedCochainHDualFiltrationEquiv P₀ j p).toEquiv.subsingleton_congr.mpr inferInstance)

/-- **Dual holonomicity**: if `M` is holonomic and `D ≃+ Ext^n(M, A)` is `A`-equivariant,
then `D` is holonomic. -/
theorem isHolonomic_of_extEquiv {K σ M D : Type u} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [AddCommGroup D] [Module K D]
    [Module (WeylAlgebra K σ) D] [IsScalarTower K (WeylAlgebra K σ) D] (hM : IsHolonomic K σ M)
    (eD : D ≃+ Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) M)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (Fintype.card σ))
    (heD : ∀ (w : WeylAlgebra K σ) (d : D), eD (w • d) =
      (eD d).comp (Abelian.Ext.mk₀ (rightTransposeEndHom K σ w)) (add_zero (Fintype.card σ))) :
    IsHolonomic K σ D := by
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  obtain ⟨E, _, _, _, _, eE, Γ_E, hΓE, htop, hfin, B, heE, hbound⟩ :=
    exists_goodFiltration_ext_bound_of_finite (K := K) (σ := σ) (N := M) (Fintype.card σ)
  let f : E ≃ₗ[WeylAlgebra K σ] D :=
    { toAddEquiv := eE.trans eD.symm
      map_smul' := fun w x ↦ eD.injective (by
        change eD (eD.symm (eE (w • x))) = eD (w • eD.symm (eE x))
        rw [eD.apply_symm_apply, heD, eD.apply_symm_apply, heE]) }
  let fK := f.restrictScalars K
  let Γ_D : ℕ → Submodule K D := fun k ↦ (Γ_E k).map fK.toLinearMap
  refine (isHolonomic_iff K σ D).mpr ⟨Γ_D, (isHolonomicFiltration_iff K σ Γ_D).mpr
    ⟨(isBernsteinFiltration_iff K σ Γ_D).mpr ⟨fun _ _ h ↦ Submodule.map_mono (hΓE.mono h),
      fun _ _ a ha _ ⟨y, hy, hyx⟩ ↦ ⟨a • y, hΓE.smul_mem ha hy, hyx ▸ f.map_smul a y⟩⟩,
      top_unique fun d _ ↦ by
        obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed Γ_E hΓE.mono.directed_le).mp
          (htop ▸ Submodule.mem_top : f.symm d ∈ ⨆ k : ℕ, Γ_E k)
        exact Submodule.mem_iSup_of_mem k ⟨f.symm d, hk, f.apply_symm_apply d⟩,
      fun k ↦ let _ := hfin k; Module.Finite.equiv (fK.submoduleMap (Γ_E k)), B, 0, fun k _ ↦ by
        dsimp only [Γ_D]; rw [← (fK.submoduleMap (Γ_E k)).finrank_eq]
        simpa only [show 2 * Fintype.card σ - Fintype.card σ = Fintype.card σ by omega]
          using hbound k⟩⟩

/-- **Bernstein duality**: if `M` is holonomic and `D ≃+ Ext^n(M, A)`, `DD ≃+ Ext^n(D, A)` are
`A`-equivariant, then `Ext^j(M, A) = 0` for all `j ≠ n`, `D` is holonomic, and `M ≃ₗ[A] DD`. -/
theorem bernstein_duality_of_extEquiv {K σ M D DD : Type u} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [AddCommGroup D] [Module K D]
    [Module (WeylAlgebra K σ) D] [IsScalarTower K (WeylAlgebra K σ) D]
    [AddCommGroup DD] [Module (WeylAlgebra K σ) DD] (hM : IsHolonomic K σ M)
    (eD : D ≃+ Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) M)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (Fintype.card σ))
    (heD : ∀ (w : WeylAlgebra K σ) (d : D), eD (w • d) =
      (eD d).comp (Abelian.Ext.mk₀ (rightTransposeEndHom K σ w)) (add_zero (Fintype.card σ)))
    (eDD : DD ≃+ Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) D)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) (Fintype.card σ))
    (heDD : ∀ (w : WeylAlgebra K σ) (dd : DD), eDD (w • dd) =
      (eDD dd).comp (Abelian.Ext.mk₀ (rightTransposeEndHom K σ w)) (add_zero (Fintype.card σ))) :
    (∀ j ≠ Fintype.card σ, Subsingleton (Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) M)
        (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j)) ∧
      IsHolonomic K σ D ∧ Nonempty (M ≃ₗ[WeylAlgebra K σ] DD) := by
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  have _ := hasProjectiveDimensionLE_of_moduleFinite (K := K) (σ := σ) (N := M)
  obtain ⟨P⟩ := FiniteProjResolution.exists_of_hasProjectiveDimensionLE
    (A := WeylAlgebra K σ) (M := M) (Fintype.card σ)
  exact ⟨fun _ hj ↦ subsingleton_ext_of_isHolonomic_of_ne hM hj,
    isHolonomic_of_extEquiv hM eD heD, nonempty_bidual_linearEquiv_of_extEquiv P
      (fun _ hj ↦ subsingleton_ext_of_isHolonomic_of_ne hM hj.ne) eD heD eDD heDD⟩

end HolonomicDuality

/-! ### Section 3: Concrete `[Nontrivial]` Witness on `WeylAlgebra ℚ (Fin 1)` -/

section Witness

private abbrev ratFinOneI : Submodule (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1)) :=
  Submodule.span (WeylAlgebra ℚ (Fin 1)) {D ℚ (0 : Fin 1)}

private noncomputable abbrev ratFinOneFiltration (k : ℕ) :
    Submodule ℚ (WeylAlgebra ℚ (Fin 1) ⧸ ratFinOneI) :=
  Submodule.span ℚ (Set.range fun m : Fin (k + 1) ↦
    (Submodule.Quotient.mk (X ℚ (0 : Fin 1) ^ m.1) : WeylAlgebra ℚ (Fin 1) ⧸ ratFinOneI))

private lemma isHolonomic_ratFinOneQuot :
    IsHolonomic ℚ (Fin 1) (WeylAlgebra ℚ (Fin 1) ⧸ ratFinOneI) := by
  classical
  let Q := WeylAlgebra ℚ (Fin 1) ⧸ ratFinOneI
  have hmem (m k : ℕ) (hm : m ≤ k) :
      (Submodule.Quotient.mk (X ℚ (0 : Fin 1) ^ m) : Q) ∈ ratFinOneFiltration k :=
    Submodule.subset_span ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
  have hspan (g : WeylAlgebra ℚ (Fin 1)) (q : ℕ)
      (hg : ∀ m : Fin (q + 1), g • (Submodule.Quotient.mk (X ℚ (0 : Fin 1) ^ m.1) : Q) ∈
        ratFinOneFiltration (q + 1)) ⦃v : Q⦄ (hv : v ∈ ratFinOneFiltration q) :
      g • v ∈ ratFinOneFiltration (q + 1) := by
    refine Submodule.span_induction (p := fun z _ ↦ g • z ∈ ratFinOneFiltration (q + 1))
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [smul_add]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [smul_comm]; exact Submodule.smul_mem _ r ha) hv
    rintro _ ⟨m, hm⟩; exact hm ▸ hg m
  have hX (i : Fin 1) (q : ℕ) ⦃v : Q⦄ (hv : v ∈ ratFinOneFiltration q) :
      X ℚ i • v ∈ ratFinOneFiltration (q + 1) := by
    obtain rfl : i = 0 := Subsingleton.elim i 0; refine hspan (X ℚ 0) q (fun m ↦ ?_) hv
    change (Submodule.Quotient.mk (X ℚ 0 * X ℚ 0 ^ m.1) : Q) ∈ ratFinOneFiltration (q + 1)
    rw [← pow_succ']; exact hmem (m.1 + 1) (q + 1) (by omega)
  have hD (i : Fin 1) (q : ℕ) ⦃v : Q⦄ (hv : v ∈ ratFinOneFiltration q) :
      D ℚ i • v ∈ ratFinOneFiltration (q + 1) := by
    obtain rfl : i = 0 := Subsingleton.elim i 0; refine hspan (D ℚ 0) q (fun m ↦ ?_) hv
    have h0 : (Submodule.Quotient.mk (X ℚ (0 : Fin 1) ^ m.1 * D ℚ (0 : Fin 1)) : Q) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ratFinOneI.smul_mem (X ℚ 0 ^ m.1) (Submodule.subset_span (Set.mem_singleton _))
    change (Submodule.Quotient.mk (D ℚ 0 * X ℚ 0 ^ m.1) : Q) ∈ ratFinOneFiltration (q + 1)
    rw [D_mul_X_pow_self, Submodule.Quotient.mk_add, h0, zero_add,
      show (Submodule.Quotient.mk (m.1 • X ℚ 0 ^ (m.1 - 1)) : Q) =
        m.1 • Submodule.Quotient.mk (X ℚ 0 ^ (m.1 - 1)) from map_nsmul ratFinOneI.mkQ _ _]
    exact nsmul_mem (hmem (m.1 - 1) (q + 1) (by omega)) m.1
  have hΓB := IsBernsteinFiltration.of_generators (fun _ _ hab ↦
    Submodule.span_mono (Set.range_subset_iff.mpr fun m ↦ ⟨⟨m.1, by omega⟩, rfl⟩)) hX hD
  have htop : (⨆ k : ℕ, ratFinOneFiltration k) = ⊤ := top_unique fun z _ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨p, hp⟩ := Algebra.Filtration.exists_mem (bernsteinFiltration ℚ (Fin 1)) a
    have hm := hΓB.smul_mem hp (hmem 0 0 le_rfl)
    rw [pow_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at hm
    exact Submodule.mem_iSup_of_mem (p + 0) hm
  have hbd (k : ℕ) (_ : k ≥ 0) :
      Module.finrank ℚ (ratFinOneFiltration k) ≤ 1 * (k + 1) ^ Fintype.card (Fin 1) := by
    rw [Fintype.card_fin, pow_one, one_mul]; exact (finrank_span_le_card _).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin _))
  exact (isHolonomic_iff ℚ (Fin 1) Q).mpr ⟨ratFinOneFiltration,
    (isHolonomicFiltration_iff ℚ (Fin 1) ratFinOneFiltration).mpr
      ⟨hΓB, htop, fun _ ↦ Module.Finite.span_of_finite ℚ (Set.finite_range _), 1, 0, hbd⟩⟩

private theorem witness_ext_vanish_and_holonomic_rat_fin_one :
    let A := WeylAlgebra ℚ (Fin 1); let Q := A ⧸ Submodule.span A ({D ℚ (0 : Fin 1)} : Set A)
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℚ D) (_ : Module A D) (_ : IsScalarTower ℚ A D)
      (eD : D ≃+ Abelian.Ext.{0} (ModuleCat.of A Q) (ModuleCat.of A A) 1),
      Nontrivial Q ∧ Nontrivial D ∧ IsHolonomic ℚ (Fin 1) Q ∧ IsHolonomic ℚ (Fin 1) D ∧
      (∀ j ≠ 1, Subsingleton (Abelian.Ext.{0} (ModuleCat.of A Q) (ModuleCat.of A A) j)) ∧
      (∀ (w : A) (d : D), eD (w • d) =
        (eD d).comp (Abelian.Ext.mk₀ (rightTransposeEndHom ℚ (Fin 1) w)) (add_zero 1)) := by
  intro A Q; obtain ⟨P, _, hQnt, hDnt, _, _⟩ := exists_lengthOne_quotient_D_bidual_rat_fin_one
  have hQ_hol : IsHolonomic ℚ (Fin 1) Q := isHolonomic_ratFinOneQuot
  exact ⟨dualProjCochainH P 1, inferInstance, inferInstance, inferInstance, inferInstance,
    dualProjCochainHEquivExt P 1, hQnt, hDnt, hQ_hol,
    isHolonomic_of_extEquiv (K := ℚ) (σ := Fin 1) hQ_hol
      (dualProjCochainHEquivExt P 1) (dualProjCochainHEquivExt_smul P 1),
    fun j hj ↦ subsingleton_ext_of_isHolonomic_of_ne hQ_hol (by simpa using hj),
    dualProjCochainHEquivExt_smul P 1⟩

end Witness

end PaperLib.WeylAlgebra
