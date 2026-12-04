module

public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prime

/-!
# Symmetric-Square Kernel, Genus-One Generation, and Eigenvector Hyperplane Reduction

Foundational linear-algebraic infrastructure for the degree-two symmetric power `Sym²_R V`, modeled
on the homogeneous submodule `TauCeti.SymmetricAlgebra.homogeneousSubmodule` with induced
representation `Representation.symmetricAlgebraHomogeneous ρ 2`:

* **Kernel**: over any integral domain `R` and free `R`-module `V`, an endomorphism
  `f : V →ₗ[R] V` acts as the identity on `Sym²_R V` if and only if `f = id` or `f = -id`,
  without characteristic assumptions.
* **Genus one**: when `finrank K V = 1`, `Sym²_K V` is `1`-dimensional, every `f ∉ {±id}` induces
  a pseudoreflection, and `R(Sym² ρ) ⊔ ker(Sym² ρ) = ⊤`.
* **Eigenvector hyperplane reduction**: over an algebraically closed field `L`, if
  `Sym²(f) - id` has rank at most `1` for `f : V ≃ₗ[L] V`, then `f` has an eigenspace of
  codimension at most `1`.
* **Base change**: for any field extension `L / K` and degree `n`, the rank of
  `Symⁿ(f ⊗_K L) - id` equals the codimension of the fixed subspace of `Symⁿ(f)`.

## Main declarations

In `TauCeti.SymmetricAlgebra`:
* `homogeneousSubmoduleMapₛₗ_two_id`, `homogeneousSubmoduleMapₛₗ_two_neg_id`,
  `homogeneousSubmoduleMapₛₗ_two_eq_id_iff`: action of `±id` and kernel criterion for `Sym²(f)`.
* `finrank_homogeneousSubmodule_two_of_finrank_eq_one`,
  `finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_one`:
  genus-one dimension and pseudoreflection criterion.
* `exists_ne_zero_finrank_quotient_ker_sub_smul_le_one`: eigenvector hyperplane reduction over
  algebraically closed fields.
* `finrank_range_homogeneousSubmoduleMapₛₗ_baseChange_sub_id`: base-change invariance of the
  codimension of the fixed subspace of `Symⁿ(f)`.

In `Representation`:
* `mem_ker_symmetricAlgebraHomogeneous_two_iff`, `ker_symmetricAlgebraHomogeneous_two_eq`:
  kernel of `Sym² ρ`.
* `pseudoreflectionSubgroup_sup_ker_sym2_eq_top_of_finrank_eq_one`:
  genus-one universal pseudoreflection generation.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The degree-two symmetric-power map of the identity endomorphism is the identity. -/
@[simp]
theorem homogeneousSubmoduleMapₛₗ_two_id :
    homogeneousSubmoduleMapₛₗ (LinearMap.id : V →ₗ[R] V) 2 = LinearMap.id := by
  ext x
  simp [_root_.SymmetricAlgebra.mapₛₗ_eq_map]

/-- The degree-two symmetric-power map of the central inversion endomorphism `-id` is the
identity. -/
@[simp]
theorem homogeneousSubmoduleMapₛₗ_two_neg_id :
    homogeneousSubmoduleMapₛₗ (-LinearMap.id : V →ₗ[R] V) 2 = LinearMap.id := by
  ext ⟨s, hs⟩
  simp only [coe_homogeneousSubmoduleMapₛₗ_apply, _root_.SymmetricAlgebra.mapₛₗ_eq_map,
    RingHom.coe_coe, LinearMap.id_apply]
  have h := AlgHom.apply_eq_pow_mul_of_forall_ι_eq (_root_.SymmetricAlgebra.map R LinearMap.id)
    (_root_.SymmetricAlgebra.map R (-LinearMap.id)) (-1 : _root_.SymmetricAlgebra R V)
    (fun m ↦ by simp) hs
  simpa using h

private lemma ι_mul_ι_mem_homogeneousSubmodule_two (u v : V) :
    _root_.SymmetricAlgebra.ι R V u * _root_.SymmetricAlgebra.ι R V v ∈
      homogeneousSubmodule R V 2 := by
  simpa using SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule R V u)
    (ι_mem_homogeneousSubmodule R V v)

private lemma map_ι_mul_ι_eq_of_homogeneousSubmoduleMapₛₗ_two_eq_id {f : V →ₗ[R] V}
    (h : homogeneousSubmoduleMapₛₗ f 2 = LinearMap.id) (u v : V) :
    _root_.SymmetricAlgebra.ι R V (f u) * _root_.SymmetricAlgebra.ι R V (f v) =
      _root_.SymmetricAlgebra.ι R V u * _root_.SymmetricAlgebra.ι R V v := by
  have hmem := ι_mul_ι_mem_homogeneousSubmodule_two (R := R) u v
  have hx := congrArg Subtype.val (LinearMap.congr_fun h ⟨_, hmem⟩)
  simpa [coe_homogeneousSubmoduleMapₛₗ_apply, _root_.SymmetricAlgebra.mapₛₗ_eq_map] using hx

private lemma eq_one_of_smul_ι_basis_mul {ι : Type*} (b : Module.Basis ι R V) (i j : ι) {r : R}
    (h : r • (_root_.SymmetricAlgebra.ι R V (b i) * _root_.SymmetricAlgebra.ι R V (b j)) =
      _root_.SymmetricAlgebra.ι R V (b i) * _root_.SymmetricAlgebra.ι R V (b j)) :
    r = 1 := by
  classical
  have hmv := congrArg (fun x ↦
    (_root_.SymmetricAlgebra.equivMvPolynomial b x).coeff
      (Finsupp.single i 1 + Finsupp.single j 1)) h
  rw [map_smul, map_mul, _root_.SymmetricAlgebra.equivMvPolynomial_ι_apply,
    _root_.SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.coeff_C_mul] at hmv
  have h1 : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ι R).coeff
      (Finsupp.single i 1 + Finsupp.single j 1) = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
  rwa [h1, mul_one] at hmv

end CommRing

section Domain

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]

private lemma prime_ι_basis {ι : Type*} (b : Module.Basis ι R V) (i : ι) :
    Prime (_root_.SymmetricAlgebra.ι R V (b i)) := by
  rw [← _root_.SymmetricAlgebra.equivMvPolynomial_symm_X b i, MulEquiv.prime_iff]
  exact MvPolynomial.prime_X

variable [Module.Free R V]

/-- Over an integral domain, the degree-two symmetric-power endomorphism induced by an
endomorphism `f` of a free module is the identity if and only if `f = id` or `f = -id`. -/
theorem homogeneousSubmoduleMapₛₗ_two_eq_id_iff (f : V →ₗ[R] V) :
    homogeneousSubmoduleMapₛₗ f 2 = LinearMap.id ↔ f = LinearMap.id ∨ f = -LinearMap.id := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let b := Module.Free.chooseBasis R V
    by_cases hI : Nonempty (Module.Free.ChooseBasisIndex R V)
    · obtain ⟨i₀⟩ := hI
      have hdiag (i : Module.Free.ChooseBasisIndex R V) :
          ∃ c : R, c * c = 1 ∧ f (b i) = c • b i := by
        have h1 := map_ι_mul_ι_eq_of_homogeneousSubmoduleMapₛₗ_two_eq_id h (b i) (b i)
        have hdvd : _root_.SymmetricAlgebra.ι R V (b i) ∣
            _root_.SymmetricAlgebra.ι R V (f (b i)) * _root_.SymmetricAlgebra.ι R V (f (b i)) :=
          ⟨_root_.SymmetricAlgebra.ι R V (b i), h1⟩
        have hdvd1 : _root_.SymmetricAlgebra.ι R V (b i) ∣
            _root_.SymmetricAlgebra.ι R V (f (b i)) :=
          ((prime_ι_basis b i).dvd_or_dvd hdvd).elim id id
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (_root_.SymmetricAlgebra.ι_dvd_ι_iff.mp hdvd1)
        refine ⟨c, ?_, hc.symm⟩
        rw [← hc, map_smul, smul_mul_smul_comm] at h1
        exact eq_one_of_smul_ι_basis_mul b i i h1
      choose c hc_sq hfb using hdiag
      have hcc (i : Module.Free.ChooseBasisIndex R V) : c i = c i₀ := by
        have h1 := map_ι_mul_ι_eq_of_homogeneousSubmoduleMapₛₗ_two_eq_id h (b i₀) (b i)
        rw [hfb i₀, hfb i, map_smul, map_smul, smul_mul_smul_comm] at h1
        have hmul : c i₀ * c i = 1 := eq_one_of_smul_ι_basis_mul b i₀ i h1
        calc c i = (c i₀ * c i₀) * c i := by rw [hc_sq i₀, one_mul]
          _ = c i₀ * (c i₀ * c i) := mul_assoc _ _ _
          _ = c i₀ := by rw [hmul, mul_one]
      have hf_eq : f = c i₀ • LinearMap.id := b.ext fun i ↦ by
        rw [hfb i, hcc i, LinearMap.smul_apply, LinearMap.id_apply]
      rcases mul_self_eq_one_iff.mp (hc_sq i₀) with hc1 | hcn1
      · exact Or.inl (by rw [hf_eq, hc1, one_smul])
      · exact Or.inr (by rw [hf_eq, hcn1, neg_one_smul])
    · have : IsEmpty (Module.Free.ChooseBasisIndex R V) := not_nonempty_iff.mp hI
      exact Or.inl (b.ext isEmptyElim)
  · rintro (rfl | rfl)
    · exact homogeneousSubmoduleMapₛₗ_two_id
    · exact homogeneousSubmoduleMapₛₗ_two_neg_id

end Domain

end TauCeti.SymmetricAlgebra

namespace Representation

open TauCeti.SymmetricAlgebra

variable {R G V : Type*} [CommRing R] [IsDomain R] [Group G] [AddCommGroup V] [Module R V]
  [Module.Free R V] (ρ : Representation R G V)

/-- Over an integral domain, an element `g` lies in the kernel of the degree-two symmetric-power
representation on a free module if and only if `ρ g = id` or `ρ g = -id`. -/
theorem mem_ker_symmetricAlgebraHomogeneous_two_iff {g : G} :
    g ∈ (symmetricAlgebraHomogeneous ρ 2).ker ↔ ρ g = LinearMap.id ∨ ρ g = -LinearMap.id := by
  rw [MonoidHom.mem_ker, Module.End.one_eq_id, symmetricAlgebraHomogeneous_apply,
    homogeneousSubmoduleMapₛₗ_two_eq_id_iff]

/-- Over an integral domain, the underlying set of the kernel of the degree-two symmetric-power
representation on a free module consists of the elements acting as `id` or `-id`. -/
theorem ker_symmetricAlgebraHomogeneous_two_eq :
    ((symmetricAlgebraHomogeneous ρ 2).ker : Set G) =
      {g : G | ρ g = LinearMap.id ∨ ρ g = -LinearMap.id} := by
  ext g
  exact mem_ker_symmetricAlgebraHomogeneous_two_iff ρ

end Representation

namespace TauCeti.SymmetricAlgebra

section GenusOne

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `V` is a `1`-dimensional vector space over a field `K`, then the degree-two homogeneous
submodule `Sym²_K V` is also `1`-dimensional. -/
theorem finrank_homogeneousSubmodule_two_of_finrank_eq_one (hV : Module.finrank K V = 1) :
    Module.finrank K (homogeneousSubmodule K V 2) = 1 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  rw [finrank_homogeneousSubmodule, hV, Nat.multichoose_eq]
  decide

/-- On a `1`-dimensional vector space `V` over a field `K`, the fixed subspace of the degree-two
symmetric-power endomorphism induced by `f : V →ₗ[K] V` has codimension `1` if and only if
`f ≠ id` and `f ≠ -id`. -/
theorem finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_one
    (hV : Module.finrank K V = 1) (f : V →ₗ[K] V) :
    Module.finrank K
        (homogeneousSubmodule K V 2 ⧸ (homogeneousSubmoduleMapₛₗ f 2).fixedSubmodule) = 1 ↔
      f ≠ LinearMap.id ∧ f ≠ -LinearMap.id := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  have hdim := finrank_homogeneousSubmodule_two_of_finrank_eq_one hV
  have hadd := Submodule.finrank_quotient_add_finrank
    (homogeneousSubmoduleMapₛₗ f 2).fixedSubmodule
  rw [hdim] at hadd
  rw [← not_or, ← homogeneousSubmoduleMapₛₗ_two_eq_id_iff,
    ← LinearMap.fixedSubmodule_eq_top_iff]
  refine ⟨fun hq htop ↦ ?_, fun hne ↦ ?_⟩
  · have htop' : Module.finrank K (homogeneousSubmoduleMapₛₗ f 2).fixedSubmodule = 1 := by
      rw [htop, finrank_top, hdim]
    omega
  · have hlt : Module.finrank K (homogeneousSubmoduleMapₛₗ f 2).fixedSubmodule < 1 := by
      rw [← hdim]
      exact Submodule.finrank_lt hne
    omega

end GenusOne

end TauCeti.SymmetricAlgebra

namespace Representation

open TauCeti.SymmetricAlgebra

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- For any representation `ρ` of a group `G` on a `1`-dimensional vector space `V`, the
pseudoreflections and the kernel of the degree-two symmetric-power representation generate `G`. -/
theorem pseudoreflectionSubgroup_sup_ker_sym2_eq_top_of_finrank_eq_one
    (ρ : Representation K G V) (hV : Module.finrank K V = 1) :
    (symmetricAlgebraHomogeneous ρ 2).pseudoreflectionSubgroup ⊔
        (symmetricAlgebraHomogeneous ρ 2).ker = ⊤ := by
  rw [eq_top_iff]
  intro g _
  by_cases hg : g ∈ (symmetricAlgebraHomogeneous ρ 2).ker
  · exact Subgroup.mem_sup_right hg
  · refine Subgroup.mem_sup_left
      ((symmetricAlgebraHomogeneous ρ 2).mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one ?_)
    rw [symmetricAlgebraHomogeneous_apply,
      finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_one hV,
      ← not_or, ← mem_ker_symmetricAlgebraHomogeneous_two_iff ρ]
    exact hg

end Representation

namespace TauCeti.SymmetricAlgebra

section EigenvectorHyperplane

variable {L V : Type*} [Field L] [IsAlgClosed L] [AddCommGroup V] [Module L V]

/-- Over an algebraically closed field `L`, if `V` has positive finite dimension and an invertible
linear endomorphism `f : V ≃ₗ[L] V` induces a degree-two symmetric-square variation
`Sym²(f) - id` of rank at most `1`, then there exists a nonzero scalar `μ : L` whose eigenspace
`ker(f - μ • id)` has codimension at most `1` in `V`. -/
theorem exists_ne_zero_finrank_quotient_ker_sub_smul_le_one
    (hV : 1 ≤ Module.finrank L V) (f : V ≃ₗ[L] V)
    (hrank : Module.finrank L
      (LinearMap.range (homogeneousSubmoduleMapₛₗ f.toLinearMap 2 - LinearMap.id)) ≤ 1) :
    ∃ μ : L, μ ≠ 0 ∧
      Module.finrank L (V ⧸ LinearMap.ker (f.toLinearMap - μ • LinearMap.id)) ≤ 1 := by
  have : FiniteDimensional L V := FiniteDimensional.of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := L) (by omega)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.toLinearMap
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := hc.exists_hasEigenvector
  have hfv₁ : f v₁ = c • v₁ := Module.End.mem_eigenspace_iff.mp hv₁_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hfv₁
    exact hv₁_ne (f.injective (hfv₁.trans (map_zero f).symm))
  refine ⟨c⁻¹, inv_ne_zero hc_ne, ?_⟩
  let ψ : V →ₗ[L] homogeneousSubmodule L V 2 :=
    { toFun w := ⟨_root_.SymmetricAlgebra.ι L V v₁ * _root_.SymmetricAlgebra.ι L V w,
        ι_mul_ι_mem_homogeneousSubmodule_two v₁ w⟩
      map_add' w₁ w₂ := Subtype.ext (by simp [map_add, mul_add])
      map_smul' r w := Subtype.ext (by simp [map_smul]) }
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ hw ↦
    _root_.SymmetricAlgebra.ι_injective L V
      ((_root_.SymmetricAlgebra.isLeftRegular_ι (R := L) hv₁_ne) (congrArg Subtype.val hw))
  let T : homogeneousSubmodule L V 2 →ₗ[L] homogeneousSubmodule L V 2 :=
    homogeneousSubmoduleMapₛₗ f.toLinearMap 2 - LinearMap.id
  let g : V →ₗ[L] V := c • f.toLinearMap - LinearMap.id
  have hinter (w : V) : T (ψ w) = ψ (g w) := Subtype.ext <| by
    have hval : (T (ψ w) : _root_.SymmetricAlgebra L V) =
        _root_.SymmetricAlgebra.ι L V (f v₁) * _root_.SymmetricAlgebra.ι L V (f w) -
          _root_.SymmetricAlgebra.ι L V v₁ * _root_.SymmetricAlgebra.ι L V w := by
      simp [T, ψ, _root_.SymmetricAlgebra.mapₛₗ_eq_map]
    change (T (ψ w) : _root_.SymmetricAlgebra L V) =
      _root_.SymmetricAlgebra.ι L V v₁ * _root_.SymmetricAlgebra.ι L V (c • f w - w)
    rw [hval, hfv₁, map_smul, map_sub, map_smul, smul_mul_assoc, ← mul_smul_comm, mul_sub]
  have hmap_le : LinearMap.range (ψ ∘ₗ g) ≤ LinearMap.range T := by
    rintro _ ⟨w, rfl⟩
    exact ⟨ψ w, hinter w⟩
  have hker_g : LinearMap.ker (ψ ∘ₗ g) = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, map_eq_zero_iff ψ hψ_inj]
  have hker_eq : LinearMap.ker (f.toLinearMap - c⁻¹ • LinearMap.id) = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, g, sub_eq_zero]
    constructor <;> intro hx
    · rw [hx, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    · calc f x = (c⁻¹ * c) • f x := by rw [inv_mul_cancel₀ hc_ne, one_smul]
        _ = c⁻¹ • (c • f x) := mul_smul _ _ _
        _ = c⁻¹ • x := by rw [hx]
  calc Module.finrank L (V ⧸ LinearMap.ker (f.toLinearMap - c⁻¹ • LinearMap.id))
      = Module.finrank L (V ⧸ LinearMap.ker (ψ ∘ₗ g)) := by rw [hker_eq, hker_g]
    _ = Module.finrank L (LinearMap.range (ψ ∘ₗ g)) := (ψ ∘ₗ g).quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank L (LinearMap.range T) := Submodule.finrank_mono hmap_le
    _ ≤ 1 := hrank

end EigenvectorHyperplane

section BaseChange

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]

/-- For any field extension `L / K` and linear endomorphism `f : V →ₗ[K] V`, the rank of
`Symⁿ(f ⊗_K L) - id` over `L` equals the codimension of the fixed subspace of `Symⁿ(f)` over `K`.
-/
theorem finrank_range_homogeneousSubmoduleMapₛₗ_baseChange_sub_id (f : V →ₗ[K] V) (n : ℕ) :
    Module.finrank L
        (LinearMap.range (homogeneousSubmoduleMapₛₗ (f.baseChange L) n - LinearMap.id)) =
      Module.finrank K
        (homogeneousSubmodule K V n ⧸ (homogeneousSubmoduleMapₛₗ f n).fixedSubmodule) := by
  let e := homogeneousSubmoduleEquivBaseChange (R := K) (S := L) (M := V) n
  let T_K : homogeneousSubmodule K V n →ₗ[K] homogeneousSubmodule K V n :=
    homogeneousSubmoduleMapₛₗ f n - LinearMap.id
  let T_L : homogeneousSubmodule L (L ⊗[K] V) n →ₗ[L] homogeneousSubmodule L (L ⊗[K] V) n :=
    homogeneousSubmoduleMapₛₗ (f.baseChange L) n - LinearMap.id
  have hcomm : e.symm.toLinearMap ∘ₗ T_K.baseChange L = T_L ∘ₗ e.symm.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro l x
    apply Subtype.ext
    have hnat := AlgHom.congr_fun (LinearMap.scalarTensorBialgEquiv_comp_map (S := L) f)
      (l ⊗ₜ[K] (x : _root_.SymmetricAlgebra K V))
    simp only [AlgHom.comp_apply, BialgEquiv.coe_toAlgEquiv, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hnat
    have he1 : (e.symm (l ⊗ₜ[K] homogeneousSubmoduleMapₛₗ f n x) :
        _root_.SymmetricAlgebra L (L ⊗[K] V)) =
        _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := K) (K := L)
          (l ⊗ₜ[K] _root_.SymmetricAlgebra.map K f (x : _root_.SymmetricAlgebra K V)) := by
      rw [coe_homogeneousSubmoduleEquivBaseChange_symm_apply, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, coe_homogeneousSubmoduleMapₛₗ_apply,
        _root_.SymmetricAlgebra.mapₛₗ_eq_map, RingHom.coe_coe]
    have he2 : (e.symm (l ⊗ₜ[K] x) : _root_.SymmetricAlgebra L (L ⊗[K] V)) =
        _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := K) (K := L)
          (l ⊗ₜ[K] (x : _root_.SymmetricAlgebra K V)) := by
      rw [coe_homogeneousSubmoduleEquivBaseChange_symm_apply, LinearMap.baseChange_tmul,
        Submodule.subtype_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T_K, T_L, LinearMap.baseChange_sub,
      LinearMap.baseChange_id, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      AddSubgroupClass.coe_sub, coe_homogeneousSubmoduleMapₛₗ_apply,
      _root_.SymmetricAlgebra.mapₛₗ_eq_map, RingHom.coe_coe, LinearMap.baseChange_tmul]
    rw [he1, he2, hnat]
  have hrange : (LinearMap.range (T_K.baseChange L)).map e.symm.toLinearMap =
      LinearMap.range T_L := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨e.symm z, (LinearMap.congr_fun hcomm z).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(T_K.baseChange L) (e w), ⟨e w, rfl⟩, by
        simpa using LinearMap.congr_fun hcomm (e w)⟩
  have hfin : Module.finrank L (LinearMap.range T_L) =
      Module.finrank L (LinearMap.range (T_K.baseChange L)) := by
    rw [← hrange, e.symm.finrank_map_eq]
  have := Module.Free.of_divisionRing K (LinearMap.range T_K)
  rw [hfin, ← LinearMap.baseChange_range,
    ← (Submodule.toBaseChange.toLinearEquiv L (LinearMap.range T_K)).finrank_eq,
    Module.finrank_baseChange, LinearMap.fixedSubmodule_eq_ker, T_K.quotKerEquivRange.finrank_eq]

end BaseChange

end TauCeti.SymmetricAlgebra
