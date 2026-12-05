module

public import PaperLib.LinearAlgebra.SymmetricAlgebra.Apolarity
public import PaperLib.RepresentationTheory.Unipotent.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Coinvariant.Character
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Multiplication
import PaperLib.RepresentationTheory.SymmetricAlgebra.ExternalProduct
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Equivariant Apolar Pairing, Differential Harmonics, and Steinberg's Orthogonal Decomposition

Equivariant differential contraction and apolar pairing on symmetric algebras of representations,
the graded $G$-harmonic submodule $\mathcal{H}_G(\rho)$, universal characteristic-zero duality with
contragredient coinvariants, Steinberg's orthogonal splitting over strict ordered fields, flat
tensor-product base change, and the characteristic-$2$ modular obstruction.

## Main declarations

- `Representation.symmetricAlgebra_apolarAction`, `Representation.apolarPairing_symmetricAlgebra`,
  `Representation.symmetricAlgebraHarmonic`, `Representation.symmetricAlgebraHarmonicRep`,
  `Representation.symmetricAlgebraHarmonicHomogeneous`,
  `Representation.mem_symmetricAlgebraHarmonic_iff_forall_apolarPairing`,
  `Representation.symmetricAlgebraHarmonicHomogeneousDualEquiv`,
  `Representation.finrank_symmetricAlgebraHarmonicHomogeneous`
- `SymmetricAlgebra.bilinApolarForm`, `SymmetricAlgebra.isSymm_bilinApolarForm_iff`,
  `SymmetricAlgebra.bilinApolarForm_self_pos`, `SymmetricAlgebra.bilinApolarForm_self_nonneg`,
  `SymmetricAlgebra.bilinApolarForm_self_eq_zero_iff`
- `Representation.equivDualOfBilinForm`,
  `Representation.map_symmetricAlgebraHilbertIdeal_of_bilinForm`,
  `Representation.symmetricAlgebraHarmonic_eq_orthogonal`,
  `Representation.isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic`,
  `Representation.symmetricAlgebraHarmonicCoinvariantEquiv`,
  `Representation.symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv`,
  `Representation.isBaseChange_subtype_symmetricAlgebraHarmonic`,
  `Representation.finrank_symmetricAlgebraHarmonic_of_flat`
- `Representation.exists_mem_and_not_mem_symmetricAlgebraHarmonic_cyclicTwoSign`,
  `Representation.not_isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic_zmodTwoSwapRep`
-/

public section
open TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra

namespace Representation
/-! ### 1. Equivariant Apolar Contraction and Differential $G$-Harmonic Modules -/
section HarmonicGeneral
variable {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
  (ρ : Representation R G M)
/-- Equivariance of `SymmetricAlgebra.apolarAction` with respect to $\rho$ and $\rho^\vee$. -/
theorem symmetricAlgebra_apolarAction (g : G) (D : SymmetricAlgebra R (Module.Dual R M))
    (f : SymmetricAlgebra R M) : ρ.symmetricAlgebra g (SymmetricAlgebra.apolarAction R M D f) =
      SymmetricAlgebra.apolarAction R M (ρ.dual.symmetricAlgebra g D) (ρ.symmetricAlgebra g f) := by
  have hdual : (ρ g).dualMap = ρ.dual g⁻¹ := by rw [dual_apply, inv_inv]; rfl
  have hcancel : SymmetricAlgebra.map R (ρ g).dualMap (ρ.dual.symmetricAlgebra g D) = D := by
    rw [hdual, ← symmetricAlgebra_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  have hmap := SymmetricAlgebra.apolarAction_map (ρ g) (ρ.dual.symmetricAlgebra g D) f
  rw [← symmetricAlgebra_apply, ← symmetricAlgebra_apply, hcancel] at hmap; exact hmap.symm

/-- Contragredient $G$-invariance of `SymmetricAlgebra.apolarPairing`. -/
theorem apolarPairing_symmetricAlgebra (g : G) (D : SymmetricAlgebra R (Module.Dual R M))
    (f : SymmetricAlgebra R M) :
    SymmetricAlgebra.apolarPairing R M (ρ.dual.symmetricAlgebra g D) (ρ.symmetricAlgebra g f) =
      SymmetricAlgebra.apolarPairing R M D f := by
  have hdual : (ρ g).dualMap = ρ.dual g⁻¹ := by rw [dual_apply, inv_inv]; rfl
  rw [ρ.symmetricAlgebra_apply, SymmetricAlgebra.apolarPairing_map, hdual, ← symmetricAlgebra_apply,
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- The differential $G$-harmonic $R$-submodule $\mathcal{H}_G(\rho) \le \mathrm{Sym}_R(M)$,
consisting of elements annihilated under `SymmetricAlgebra.apolarAction` by $I_G(\rho^\vee)$. -/
noncomputable def symmetricAlgebraHarmonic : Submodule R (SymmetricAlgebra R M) where
  carrier := {f | ∀ D ∈ ρ.dual.symmetricAlgebraHilbertIdeal,
    SymmetricAlgebra.apolarAction R M D f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {_ _} h₁ h₂ D hD := by rw [map_add, h₁ D hD, h₂ D hD, add_zero]
  smul_mem' r {_} hf D hD := by rw [map_smul, hf D hD, smul_zero]

/-- Carrier characterization of `Representation.symmetricAlgebraHarmonic`. -/
theorem symmetricAlgebraHarmonic_def : (ρ.symmetricAlgebraHarmonic : Set (SymmetricAlgebra R M)) =
    {f | ∀ D ∈ ρ.dual.symmetricAlgebraHilbertIdeal,
      SymmetricAlgebra.apolarAction R M D f = 0} := by rfl

/-- Membership criterion for `Representation.symmetricAlgebraHarmonic`. -/
@[simp, grind =] theorem mem_symmetricAlgebraHarmonic {f : SymmetricAlgebra R M} :
    f ∈ ρ.symmetricAlgebraHarmonic ↔
      ∀ D ∈ ρ.dual.symmetricAlgebraHilbertIdeal, SymmetricAlgebra.apolarAction R M D f = 0 := by rfl

/-- Macaulay apolar-annihilator characterization of `Representation.symmetricAlgebraHarmonic`. -/
theorem mem_symmetricAlgebraHarmonic_iff_hilbertIdeal_le_apolarAnnihilator
    {f : SymmetricAlgebra R M} : f ∈ ρ.symmetricAlgebraHarmonic ↔
      ρ.dual.symmetricAlgebraHilbertIdeal ≤ SymmetricAlgebra.apolarAnnihilator {f} := by
  simp only [mem_symmetricAlgebraHarmonic, IsConcreteLE.le_iff,
    SymmetricAlgebra.mem_apolarAnnihilator_singleton_iff]

/-- Invariant-generator criterion for `Representation.symmetricAlgebraHarmonic`. -/
theorem mem_symmetricAlgebraHarmonic_iff_forall_invariants_irrelevant {f : SymmetricAlgebra R M} :
    f ∈ ρ.symmetricAlgebraHarmonic ↔ ∀ D ∈ ρ.dual.symmetricAlgebraInvariants,
      D ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule R (Module.Dual R M)) →
        SymmetricAlgebra.apolarAction R M D f = 0 := by
  rw [mem_symmetricAlgebraHarmonic_iff_hilbertIdeal_le_apolarAnnihilator,
    ρ.dual.symmetricAlgebraHilbertIdeal_le_iff]
  simp only [SymmetricAlgebra.mem_apolarAnnihilator_singleton_iff]

/-- $\mathcal{H}_G(\rho)$ is stable under `Representation.symmetricAlgebra`. -/
theorem symmetricAlgebra_mem_symmetricAlgebraHarmonic (g : G) {f : SymmetricAlgebra R M}
    (hf : f ∈ ρ.symmetricAlgebraHarmonic) :
    ρ.symmetricAlgebra g f ∈ ρ.symmetricAlgebraHarmonic := by
  rw [mem_symmetricAlgebraHarmonic] at hf ⊢; intro D hD
  have hD' : ρ.dual.symmetricAlgebra g⁻¹ D ∈ ρ.dual.symmetricAlgebraHilbertIdeal := by
    have hcomap := ρ.dual.symmetricAlgebraHilbertIdeal_le_comap g⁻¹ hD
    rwa [Ideal.mem_comap, ← symmetricAlgebra_apply] at hcomap
  have heq := ρ.symmetricAlgebra_apolarAction g (ρ.dual.symmetricAlgebra g⁻¹ D) f
  have hinv : ρ.dual.symmetricAlgebra g (ρ.dual.symmetricAlgebra g⁻¹ D) = D := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hinv, hf _ hD', map_zero] at heq; exact heq.symm

/-- $\mathcal{H}_G(\rho)$ is homogeneous with respect to `homogeneousSubmodule`. -/
theorem isHomogeneous_symmetricAlgebraHarmonic :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule R M) ρ.symmetricAlgebraHarmonic := by
  classical
  intro n f hf; rw [mem_symmetricAlgebraHarmonic_iff_hilbertIdeal_le_apolarAnnihilator,
    ρ.dual.symmetricAlgebraHilbertIdeal_eq_span, Ideal.span_le]; rintro D ⟨hDinv, d, hdpos, hDd⟩
  rw [SetLike.mem_coe, SymmetricAlgebra.mem_apolarAnnihilator_singleton_iff]
  let decomp := DirectSum.decompose (homogeneousSubmodule R M) f; rcases lt_or_ge n d with hnd | hdn
  · exact SymmetricAlgebra.apolarAction_eq_zero_of_lt hDd (decomp n).2 hnd
  · by_cases hn : n ∈ decomp.support
    · have hfD : SymmetricAlgebra.apolarAction R M D f = 0 := hf D <| by
        rw [ρ.dual.symmetricAlgebraHilbertIdeal_eq_span]
        exact Ideal.subset_span ⟨hDinv, d, hdpos, hDd⟩
      have hsum : f = ∑ m ∈ decomp.support, (decomp m : SymmetricAlgebra R M) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R M) f]
      rw [hsum, map_sum] at hfD; have hproj := congrArg (fun x ↦
        (DirectSum.decompose (homogeneousSubmodule R M) x (n - d) : SymmetricAlgebra R M)) hfD
      rw [DirectSum.decompose_sum, DirectSum.decompose_zero, DFinsupp.finsetSum_apply,
        DirectSum.zero_apply, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero,
        Finset.sum_eq_single n] at hproj
      · rwa [DirectSum.decompose_of_mem_same _
          (SymmetricAlgebra.apolarAction_mem_homogeneousSubmodule hDd (decomp n).2 hdn)] at hproj
      · intro m _ hmn; rcases lt_or_ge m d with hmd | hdm
        · rw [SymmetricAlgebra.apolarAction_eq_zero_of_lt hDd (decomp m).2 hmd,
            DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
        · exact DirectSum.decompose_of_mem_ne _
            (SymmetricAlgebra.apolarAction_mem_homogeneousSubmodule hDd (decomp m).2 hdm) (by omega)
      · exact fun hn' ↦ False.elim (hn' hn)
    · have hfn : decomp n = 0 := by simpa [decomp, DFinsupp.mem_support_toFun] using hn
      change SymmetricAlgebra.apolarAction R M D (decomp n : SymmetricAlgebra R M) = 0
      rw [hfn, ZeroMemClass.coe_zero, map_zero]

/-- The subrepresentation of `Representation.symmetricAlgebra` on $\mathcal{H}_G(\rho)$. -/
noncomputable def symmetricAlgebraHarmonicRep : Representation R G ρ.symmetricAlgebraHarmonic :=
  Subrepresentation.toRepresentation
    ⟨ρ.symmetricAlgebraHarmonic, fun g _ ↦ ρ.symmetricAlgebra_mem_symmetricAlgebraHarmonic g⟩

/-- Defining subrepresentation construction of `Representation.symmetricAlgebraHarmonicRep`. -/
theorem symmetricAlgebraHarmonicRep_def : ρ.symmetricAlgebraHarmonicRep =
    Subrepresentation.toRepresentation ⟨ρ.symmetricAlgebraHarmonic,
      fun g _ ↦ ρ.symmetricAlgebra_mem_symmetricAlgebraHarmonic g⟩ := by rfl

/-- Coercing `ρ.symmetricAlgebraHarmonicRep g f` to `SymmetricAlgebra R M` recovers
`ρ.symmetricAlgebra g f`. -/
@[simp, grind =] theorem coe_symmetricAlgebraHarmonicRep_apply (g : G)
    (f : ρ.symmetricAlgebraHarmonic) :
    (ρ.symmetricAlgebraHarmonicRep g f : SymmetricAlgebra R M) = ρ.symmetricAlgebra g f := by rfl

/-- The subrepresentation on $\mathcal{H}_{G, n}(\rho)$. -/
noncomputable def symmetricAlgebraHarmonicHomogeneous (n : ℕ) :
    Representation R G ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule R M n) :=
  Subrepresentation.toRepresentation ⟨ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule R M n,
    fun g _ hf ↦ ⟨ρ.symmetricAlgebra_mem_symmetricAlgebraHarmonic g hf.1,
      ρ.symmetricAlgebra_mem_homogeneousSubmodule g hf.2⟩⟩

/-- Defining subrepresentation construction of
`Representation.symmetricAlgebraHarmonicHomogeneous`. -/
theorem symmetricAlgebraHarmonicHomogeneous_def (n : ℕ) :
    ρ.symmetricAlgebraHarmonicHomogeneous n = Subrepresentation.toRepresentation
      ⟨ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule R M n, fun g _ hf ↦
        ⟨ρ.symmetricAlgebra_mem_symmetricAlgebraHarmonic g hf.1,
          ρ.symmetricAlgebra_mem_homogeneousSubmodule g hf.2⟩⟩ := by rfl

/-- Coercing `ρ.symmetricAlgebraHarmonicHomogeneous n g f` to `SymmetricAlgebra R M` recovers
`ρ.symmetricAlgebra g f`. -/
@[simp, grind =] theorem coe_symmetricAlgebraHarmonicHomogeneous_apply (n : ℕ) (g : G)
    (f : ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule R M n)) :
    (ρ.symmetricAlgebraHarmonicHomogeneous n g f : SymmetricAlgebra R M) =
      ρ.symmetricAlgebra g f := by rfl
end HarmonicGeneral

end Representation

/-! ### 2. Bilinear Apolar Form, Symmetry, and Strict Positive-Definiteness -/
namespace SymmetricAlgebra
section BilinApolarGeneral
private theorem sym_homogeneous_eq_prod_ofFn {R M κ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis κ R M) {n : ℕ} (q : Fin n → κ) :
    (b.symmetricAlgebraHomogeneous n (Sym.ofFn q) : SymmetricAlgebra R M) =
      ∏ r : Fin n, SymmetricAlgebra.ι R M (b (q r)) := by
  rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply, Sym.coe_ofFn, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl

private theorem card_filter_eq_stabilizer_of_ofFn_eq {κ : Type*} [DecidableEq κ] {n : ℕ}
    {p q : Fin n → κ} (hst : Sym.ofFn p = Sym.ofFn q) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ q ∘ σ = p).card =
      (Sym.ofFn p).multiplicityFactorial := by
  obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hst.symm
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ q ∘ σ = p).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ p ∘ σ = p).card :=
    Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact funext fun r ↦ by simpa [← hτ] using congrFun hσ r)
      (fun _ _ _ _ h12 ↦ mul_left_cancel h12) (fun σ hσ ↦ ⟨τ * σ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact funext fun r ↦ (congrFun hτ (σ r)).trans (congrFun hσ r), by simp⟩)
  rw [hcard, Sym.card_filter_stabilizer_ofFn]

private theorem filter_comp_eq_empty_of_ofFn_ne {κ : Type*} [DecidableEq κ] {n : ℕ}
    {p q : Fin n → κ} (hst : Sym.ofFn p ≠ Sym.ofFn q) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ q ∘ σ = p) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun σ _ hqσ ↦ hst (by rw [← hqσ, Sym.ofFn_comp_perm])

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
/-- The $R$-bilinear form $\langle f, h \rangle_B =
\langle \mathrm{Sym}_R(B)(f), h \rangle_{\mathrm{apol}}$ on $\mathrm{Sym}_R(M)$ induced by $B$. -/
noncomputable def bilinApolarForm (B : LinearMap.BilinForm R M) :
    LinearMap.BilinForm R (SymmetricAlgebra R M) := (apolarPairing R M).comp (map R B).toLinearMap

/-- Defining composition formula for `SymmetricAlgebra.bilinApolarForm`. -/
theorem bilinApolarForm_def (B : LinearMap.BilinForm R M) :
    bilinApolarForm B = (apolarPairing R M).comp (map R B).toLinearMap := by rfl

/-- Evaluating `SymmetricAlgebra.bilinApolarForm B` pairs `map R B f` with `h` under
`apolarPairing`. -/
@[simp, grind =] theorem bilinApolarForm_apply (B : LinearMap.BilinForm R M)
    (f h : SymmetricAlgebra R M) : bilinApolarForm B f h = apolarPairing R M (map R B f) h := by rfl

/-- On degree-one generators, `SymmetricAlgebra.bilinApolarForm B` recovers $B$. -/
@[grind =] theorem bilinApolarForm_ι_ι (B : LinearMap.BilinForm R M) (x y : M) :
    bilinApolarForm B (ι R M x) (ι R M y) = B x y := by
  rw [bilinApolarForm_apply, map_apply_ι, apolarPairing_apply, apolarAction_ι_apply, pderiv_ι,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

private theorem bilinApolarForm_prod_ι_symm {B : LinearMap.BilinForm R M} (hB : B.IsSymm)
    {m n : ℕ} (u : Fin m → M) (v : Fin n → M) :
    bilinApolarForm B (∏ i : Fin m, ι R M (u i)) (∏ j : Fin n, ι R M (v j)) =
      bilinApolarForm B (∏ j : Fin n, ι R M (v j)) (∏ i : Fin m, ι R M (u i)) := by
  by_cases hmn : m = n
  · subst hmn; simp only [bilinApolarForm_apply, map_prod, map_apply_ι, apolarPairing_prod_ι_eq_sum]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun σ ↦
      Fintype.prod_equiv σ _ _ fun i ↦ ?_
    change B (u i) (v (σ i)) = B (v (σ i)) (u ((Equiv.inv (Equiv.Perm (Fin m)) σ) (σ i)))
    have hinv : (Equiv.inv (Equiv.Perm (Fin m)) σ) (σ i) = i := σ.symm_apply_apply i
    rw [hinv]; exact hB.eq (u i) (v (σ i))
  · have hu : ∏ i : Fin m, ι R M (u i) ∈ homogeneousSubmodule R M m := by
      simpa only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
        prod_map_ι_mem_homogeneousSubmodule R M (List.ofFn u)
    have hv : ∏ j : Fin n, ι R M (v j) ∈ homogeneousSubmodule R M n := by
      simpa only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_def] using
        prod_map_ι_mem_homogeneousSubmodule R M (List.ofFn v)
    rw [bilinApolarForm_apply, bilinApolarForm_apply,
      apolarPairing_eq_zero_of_ne (map_mem_homogeneousSubmodule B hu) hv hmn,
      apolarPairing_eq_zero_of_ne (map_mem_homogeneousSubmodule B hv) hu (Ne.symm hmn)]

private theorem span_prod_ι_eq_top : Submodule.span R {x : SymmetricAlgebra R M |
    ∃ (m : ℕ) (u : Fin m → M), x = ∏ i : Fin m, ι R M (u i)} = ⊤ := by
  let S : Set (SymmetricAlgebra R M) :=
    {x | ∃ (m : ℕ) (u : Fin m → M), x = ∏ i : Fin m, ι R M (u i)}
  rw [eq_top_iff]; rintro f -; induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, Fin.elim0, by simp⟩)
  | ι x => exact Submodule.subset_span ⟨1, fun _ ↦ x, by simp⟩
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul _ _ hx hy =>
    have hmul : Submodule.span R S * Submodule.span R S ≤ Submodule.span R S := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨m, u, rfl⟩, _, ⟨n, v, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨m + n, Fin.append u v, ?_⟩
      rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
    exact hmul (Submodule.mul_mem_mul hx hy)

/-- If $B$ is symmetric on $M$, then `SymmetricAlgebra.bilinApolarForm B` is symmetric. -/
theorem isSymm_bilinApolarForm {B : LinearMap.BilinForm R M} (hB : B.IsSymm) :
    (bilinApolarForm B).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff, LinearMap.isSymm_iff_eq_flip]
  refine LinearMap.ext_on (span_prod_ι_eq_top (R := R) (M := M)) ?_; rintro _ ⟨m, u, rfl⟩
  refine LinearMap.ext_on (span_prod_ι_eq_top (R := R) (M := M)) ?_; rintro _ ⟨n, v, rfl⟩
  exact bilinApolarForm_prod_ι_symm hB u v

/-- `SymmetricAlgebra.bilinApolarForm B` is symmetric if and only if $B$ is symmetric. -/
@[simp, grind =] theorem isSymm_bilinApolarForm_iff {B : LinearMap.BilinForm R M} :
    (bilinApolarForm B).IsSymm ↔ B.IsSymm :=
  ⟨fun h ↦ ⟨fun x y ↦ by rw [← bilinApolarForm_ι_ι B, ← bilinApolarForm_ι_ι B, h.eq]⟩,
    isSymm_bilinApolarForm⟩

private theorem bilinApolarForm_ortho_basis_homogeneous {κ : Type*} [DecidableEq κ]
    {B : LinearMap.BilinForm R M} (e : Module.Basis κ R M) (he_ortho : B.IsOrthoᵢ e)
    (n : ℕ) (s t : Sym κ n) :
    bilinApolarForm B (e.symmetricAlgebraHomogeneous n s : SymmetricAlgebra R M)
        (e.symmetricAlgebraHomogeneous n t : SymmetricAlgebra R M) = if s = t then
      (s.multiplicityFactorial : R) * ((s : Multiset κ).map fun i ↦ B (e i) (e i)).prod else 0 := by
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s; obtain ⟨q, rfl⟩ := Sym.ofFn_surjective t
  rw [sym_homogeneous_eq_prod_ofFn, sym_homogeneous_eq_prod_ofFn,
    bilinApolarForm_apply, map_prod (map R B)]; simp only [map_apply_ι, apolarPairing_prod_ι_eq_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n), (∏ r : Fin n, B (e (p r)) (e (q (σ r)))) =
      if q ∘ σ = p then ∏ r : Fin n, B (e (p r)) (e (p r)) else 0 := fun σ ↦ by
    by_cases h : q ∘ σ = p
    · rw [ite_eq_left h]; exact Finset.prod_congr rfl fun r _ ↦ by
        have hr : q (σ r) = p r := congrFun h r; rw [hr]
    · rw [ite_eq_right h]; obtain ⟨r, hr⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ r) (he_ortho (Ne.symm hr))
  simp_rw [hterm]; by_cases hst : Sym.ofFn p = Sym.ofFn q
  · rw [ite_eq_left hst, ← Finset.sum_filter, Finset.sum_const,
      card_filter_eq_stabilizer_of_ofFn_eq hst, nsmul_eq_mul, Sym.coe_ofFn,
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  · rw [ite_eq_right hst, ← Finset.sum_filter,
      filter_comp_eq_empty_of_ofFn_ne hst, Finset.sum_empty]
end BilinApolarGeneral

section BilinApolarPosDef
variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
private theorem bilinApolarForm_homogeneous_self_pos {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x) {n : ℕ}
    {g : homogeneousSubmodule K M n} (hg : g ≠ 0) : 0 < bilinApolarForm B g.1 g.1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero; obtain ⟨e, he_ortho⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB_symm)
  let bn := e.symmetricAlgebraHomogeneous n
  have hdiag_pos : ∀ s : Sym (Fin (Module.finrank K M)) n,
      0 < bilinApolarForm B (bn s).1 (bn s).1 := fun s ↦ by
    rw [bilinApolarForm_ortho_basis_homogeneous e he_ortho n s s, ite_eq_left rfl]
    refine mul_pos (Nat.cast_pos.mpr s.multiplicityFactorial_pos) ?_
    obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
    rw [Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_pos fun r _ ↦ hB_pos (e (p r)) (e.ne_zero (p r))
  have hsum : (g : SymmetricAlgebra K M) = ∑ s, bn.repr g s • (bn s).1 := by
    conv_lhs => rw [← bn.sum_repr g]
    rw [Submodule.coe_sum]; rfl
  rw [hsum, map_sum (bilinApolarForm B), LinearMap.sum_apply]
  have hrow : ∀ s : Sym (Fin (Module.finrank K M)) n,
      bilinApolarForm B (bn.repr g s • (bn s).1) (∑ t, bn.repr g t • (bn t).1) =
        (bn.repr g s) ^ 2 * bilinApolarForm B (bn s).1 (bn s).1 := fun s ↦ by
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.sum_eq_single s]
    · rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
    · intro t _ hts; rw [map_smul, smul_eq_mul,
        bilinApolarForm_ortho_basis_homogeneous e he_ortho n s t, ite_eq_right hts.symm, mul_zero]
    · exact fun hs ↦ False.elim (hs (Finset.mem_univ s))
  simp_rw [hrow]; obtain ⟨s₀, hs₀⟩ : ∃ s₀, bn.repr g s₀ ≠ 0 := by
    by_contra! hall; exact hg (bn.ext_elem fun s ↦ by simp [hall s])
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (sq_nonneg _) (le_of_lt (hdiag_pos s)))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (sq_pos_of_ne_zero hs₀) (hdiag_pos s₀)⟩

/-- Strict positive-definiteness of `SymmetricAlgebra.bilinApolarForm`. -/
theorem bilinApolarForm_self_pos {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm)
    (hB_pos : ∀ x ≠ 0, 0 < B x x) {f : SymmetricAlgebra K M} (hf : f ≠ 0) :
    0 < bilinApolarForm B f f := by
  classical
  let decomp := DirectSum.decompose (homogeneousSubmodule K M) f
  have hsupp : decomp.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hf <| by
    rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K M) f]
    change ∑ n ∈ decomp.support, (decomp n : SymmetricAlgebra K M) = 0; rw [hemp, Finset.sum_empty]
  have hsum : f = ∑ n ∈ decomp.support, (decomp n : SymmetricAlgebra K M) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K M) f]
  rw [hsum, map_sum (bilinApolarForm B), LinearMap.sum_apply]; have hortho : ∀ n ∈ decomp.support,
      bilinApolarForm B (decomp n).1 (∑ m ∈ decomp.support, (decomp m : SymmetricAlgebra K M)) =
        bilinApolarForm B (decomp n).1 (decomp n).1 := fun n hn ↦ by
    rw [map_sum, Finset.sum_eq_single n]
    · exact fun m _ hmn ↦ apolarPairing_eq_zero_of_ne
        (map_mem_homogeneousSubmodule B (decomp n).2) (decomp m).2 hmn.symm
    · exact fun hn' ↦ False.elim (hn' hn)
  rw [Finset.sum_congr rfl hortho]
  exact Finset.sum_pos (fun n hn ↦ bilinApolarForm_homogeneous_self_pos hB_symm hB_pos
    (by simpa [decomp, DFinsupp.mem_support_toFun] using hn)) hsupp

/-- Nonnegativity of `SymmetricAlgebra.bilinApolarForm` on the diagonal. -/
theorem bilinApolarForm_self_nonneg {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm)
    (hB_pos : ∀ x ≠ 0, 0 < B x x) (f : SymmetricAlgebra K M) : 0 ≤ bilinApolarForm B f f := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  exact le_of_lt (bilinApolarForm_self_pos hB_symm hB_pos hf)

/-- Anisotropy of `SymmetricAlgebra.bilinApolarForm`: $\langle f, f \rangle_B = 0 \iff f = 0$. -/
theorem bilinApolarForm_self_eq_zero_iff {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm)
    (hB_pos : ∀ x ≠ 0, 0 < B x x) {f : SymmetricAlgebra K M} : bilinApolarForm B f f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ (bilinApolarForm_self_pos hB_symm hB_pos hf).ne' h,
    fun hf ↦ by simp [hf]⟩
end BilinApolarPosDef
end SymmetricAlgebra

/-! ### 3. Universal Characteristic-Zero Coinvariant Duality -/
namespace Representation
section CharZeroHelpers
private theorem apolarPairing_homogeneous_eq_zero_iff {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {n : ℕ} {f : homogeneousSubmodule K M n} :
    (∀ D : homogeneousSubmodule K (Module.Dual K M) n,
      SymmetricAlgebra.apolarPairing K M D.1 f.1 = 0) ↔ f = 0 := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf D ↦ by rw [hf, ZeroMemClass.coe_zero, map_zero]⟩
  let b := Module.Free.chooseBasis K M; let bn := b.symmetricAlgebraHomogeneous n
  let B : LinearMap.BilinForm K M := b.constr K b.coord
  have hB_ortho : B.IsOrthoᵢ b := fun i j hij ↦ by
    change B (b i) (b j) = 0
    simp [B, Module.Basis.coord_apply, hij.symm]
  refine bn.ext_elem fun s ↦ ?_; rw [map_zero, Finsupp.zero_apply]
  have h0 : SymmetricAlgebra.bilinApolarForm B (bn s).1 f.1 = 0 :=
    hf ⟨SymmetricAlgebra.map K B (bn s).1, map_mem_homogeneousSubmodule B (bn s).2⟩
  conv_lhs at h0 => rw [← bn.linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum] at h0
  simp only [SetLike.val_smul, map_smul, smul_eq_mul, bn,
    SymmetricAlgebra.bilinApolarForm_ortho_basis_homogeneous b hB_ortho n s] at h0
  by_cases hs : s ∈ (bn.repr f).support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [ite_eq_right hts.symm, mul_zero])
      (fun hs' ↦ False.elim (hs' hs)), ite_eq_left rfl] at h0
    have h1 : ((s : Multiset _).map fun i ↦ B (b i) (b i)).prod = 1 :=
      Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx; simp [B]
    rw [h1, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero)
  · exact Finsupp.notMem_support_iff.mp hs

-- Universe-polymorphic (`K : Type*`) counterpart to `forall_apolarPairing_eq_zero_iff`
-- (which specializes `R : Type` in `Apolarity.lean`).
private theorem forall_apolarPairing_eq_zero_iff_field {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {f : SymmetricAlgebra K M} :
    (∀ D : SymmetricAlgebra K (Module.Dual K M),
      SymmetricAlgebra.apolarPairing K M D f = 0) ↔ f = 0 := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf D ↦ by rw [hf, map_zero]⟩
  apply (DirectSum.decomposeLinearEquiv (homogeneousSubmodule K M)).injective; rw [map_zero]
  refine DirectSum.ext fun n ↦ apolarPairing_homogeneous_eq_zero_iff.mp fun D ↦ ?_
  let decomp := DirectSum.decompose (homogeneousSubmodule K M) f
  have hsum : f = ∑ m ∈ decomp.support, (decomp m : SymmetricAlgebra K M) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K M) f]
  have h0 := hf D.1; rw [hsum, map_sum] at h0; by_cases hn : n ∈ decomp.support
  · rwa [Finset.sum_eq_single n
      (fun m _ hmn ↦ SymmetricAlgebra.apolarPairing_eq_zero_of_ne D.2 (decomp m).2 hmn.symm)
      (fun hn' ↦ False.elim (hn' hn))] at h0
  · have hfn : decomp n = 0 := by simpa [decomp, DFinsupp.mem_support_toFun] using hn
    change SymmetricAlgebra.apolarPairing K M D.1 (decomp n : SymmetricAlgebra K M) = 0
    rw [hfn, ZeroMemClass.coe_zero, map_zero]

private noncomputable def homogeneousApolarToDual {K M : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] (n : ℕ) :
    homogeneousSubmodule K M n →ₗ[K] Module.Dual K (homogeneousSubmodule K (Module.Dual K M) n) :=
  { toFun := fun f ↦ ((SymmetricAlgebra.apolarPairing K M).flip f.1).comp
      (homogeneousSubmodule K (Module.Dual K M) n).subtype
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }

private theorem homogeneousApolarToDual_bijective {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (n : ℕ) :
    Function.Bijective (homogeneousApolarToDual (K := K) (M := M) n) := by
  have hinj : Function.Injective (homogeneousApolarToDual (K := K) (M := M) n) := fun f₁ f₂ h12 ↦ by
    rw [← sub_eq_zero, ← apolarPairing_homogeneous_eq_zero_iff]
    exact fun D ↦ by simpa [homogeneousApolarToDual, sub_eq_zero] using DFunLike.congr_fun h12 D
  have hdim : Module.finrank K (homogeneousSubmodule K M n) =
      Module.finrank K (Module.Dual K (homogeneousSubmodule K (Module.Dual K M) n)) := by
    rw [Subspace.dual_finrank_eq, finrank_homogeneousSubmodule, finrank_homogeneousSubmodule,
      Subspace.dual_finrank_eq]
  have hker : Module.finrank K (LinearMap.ker (homogeneousApolarToDual (K := K) (M := M) n)) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hrn := LinearMap.finrank_range_add_finrank_ker (homogeneousApolarToDual (K := K) (M := M) n)
  exact ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))⟩
end CharZeroHelpers

section CharZeroPairing
variable {K G M : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup M] [Module K M]
  (ρ : Representation K G M)
/-- Over a characteristic-zero field $K$, $f \in \mathcal{H}_G(\rho)$ iff
$\langle D, f \rangle_{\mathrm{apol}} = 0$ for all $D \in I_G(\rho^\vee)$. -/
theorem mem_symmetricAlgebraHarmonic_iff_forall_apolarPairing {f : SymmetricAlgebra K M} :
    f ∈ ρ.symmetricAlgebraHarmonic ↔
      ∀ D ∈ ρ.dual.symmetricAlgebraHilbertIdeal, SymmetricAlgebra.apolarPairing K M D f = 0 := by
  refine ⟨fun hf D hD ↦ by rw [SymmetricAlgebra.apolarPairing_apply, hf D hD, map_zero],
    fun hf D hD ↦ forall_apolarPairing_eq_zero_iff_field.mp fun E ↦ ?_⟩
  rw [SymmetricAlgebra.apolarPairing_apply, ← SymmetricAlgebra.apolarAction_mul_apply,
    ← SymmetricAlgebra.apolarPairing_apply]; exact hf (E * D) (Ideal.mul_mem_left _ E hD)

private noncomputable def harmonicToCoinvariantDualLinearMap : ρ.symmetricAlgebraHarmonic →ₗ[K]
    Module.Dual K (SymmetricAlgebra K (Module.Dual K M) ⧸ ρ.dual.symmetricAlgebraHilbertIdeal) where
  toFun f := (ρ.dual.symmetricAlgebraHilbertIdeal.restrictScalars K).liftQ
    ((SymmetricAlgebra.apolarPairing K M).flip f.1) fun D hD ↦ by
      rw [LinearMap.mem_ker, LinearMap.flip_apply, SymmetricAlgebra.apolarPairing_apply,
        f.2 D hD, map_zero]
  map_add' f₁ f₂ := LinearMap.ext fun x ↦ Quot.inductionOn x fun D ↦
    map_add (SymmetricAlgebra.apolarPairing K M D) f₁.1 f₂.1
  map_smul' c f := LinearMap.ext fun x ↦ Quot.inductionOn x fun D ↦
    map_smul (SymmetricAlgebra.apolarPairing K M D) c f.1

private noncomputable def harmonicHomogeneousToDualMap (n : ℕ) :
    (ρ.symmetricAlgebraHarmonicHomogeneous n).IntertwiningMap
      (ρ.dual.coinvariantAlgebraHomogeneous n).dual where
  toLinearMap :=
    { toFun := fun f ↦ (harmonicToCoinvariantDualLinearMap ρ ⟨f.1, f.2.1⟩).comp
        (quotientPiece (homogeneousSubmodule K (Module.Dual K M))
          ρ.dual.symmetricAlgebraHilbertIdeal n).subtype
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun
        ((harmonicToCoinvariantDualLinearMap ρ).map_add ⟨f₁.1, f₁.2.1⟩ ⟨f₂.1, f₂.2.1⟩) x.1
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun
        ((harmonicToCoinvariantDualLinearMap ρ).map_smul c ⟨f.1, f.2.1⟩) x.1 }
  isIntertwining' g := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    obtain ⟨D, hD, hDx⟩ := (mem_quotientPiece_iff _ _).mp x.2
    have hact : ((ρ.dual.coinvariantAlgebraHomogeneous n g⁻¹ x :
        quotientPiece (homogeneousSubmodule K (Module.Dual K M))
          ρ.dual.symmetricAlgebraHilbertIdeal n) :
        SymmetricAlgebra K (Module.Dual K M) ⧸ ρ.dual.symmetricAlgebraHilbertIdeal) =
        Ideal.Quotient.mk _ (ρ.dual.symmetricAlgebra g⁻¹ D) := by
      rw [coe_coinvariantAlgebraHomogeneous_apply, ← hDx, coinvariantAlgebra_mk]
    simp only [LinearMap.comp_apply, dual_apply, Module.Dual.transpose_apply]
    change harmonicToCoinvariantDualLinearMap ρ _ x.1 = harmonicToCoinvariantDualLinearMap ρ
      ⟨f.1, f.2.1⟩ (ρ.dual.coinvariantAlgebraHomogeneous n g⁻¹ x).1; rw [← hDx, hact]
    change SymmetricAlgebra.apolarPairing K M D (ρ.symmetricAlgebra g f.1) =
      SymmetricAlgebra.apolarPairing K M (ρ.dual.symmetricAlgebra g⁻¹ D) f.1
    have hpair := ρ.apolarPairing_symmetricAlgebra g (ρ.dual.symmetricAlgebra g⁻¹ D) f.1
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at hpair
end CharZeroPairing

section CharZeroFiniteDim
variable {K G M : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] (ρ : Representation K G M)
private theorem harmonicHomogeneousToDualMap_bijective (n : ℕ) :
    Function.Bijective (harmonicHomogeneousToDualMap ρ n) := by
  refine ⟨fun f₁ f₂ h12 ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · rw [← sub_eq_zero]
    have hsub : (⟨f₁.1 - f₂.1, Submodule.sub_mem _ f₁.2.2 f₂.2.2⟩ : homogeneousSubmodule K M n) =
        0 := apolarPairing_homogeneous_eq_zero_iff.mp fun D ↦ by
      have heval := LinearMap.congr_fun h12 ⟨Ideal.Quotient.mk _ D.1, mk_mem_quotientPiece _ _ D.2⟩
      change SymmetricAlgebra.apolarPairing K M D.1 f₁.1 =
        SymmetricAlgebra.apolarPairing K M D.1 f₂.1 at heval
      change SymmetricAlgebra.apolarPairing K M D.1 (f₁.1 - f₂.1) = 0
      rw [map_sub]; exact sub_eq_zero.mpr heval
    exact congrArg Subtype.val hsub
  · let qn : homogeneousSubmodule K (Module.Dual K M) n →ₗ[K]
        quotientPiece (homogeneousSubmodule K (Module.Dual K M))
          ρ.dual.symmetricAlgebraHilbertIdeal n :=
      ((Ideal.Quotient.mkₐ K ρ.dual.symmetricAlgebraHilbertIdeal).toLinearMap.comp
        (homogeneousSubmodule K (Module.Dual K M) n).subtype).codRestrict _
        fun D ↦ mk_mem_quotientPiece _ _ D.2
    obtain ⟨f₀, hf₀⟩ := (homogeneousApolarToDual_bijective (K := K) (M := M) n).2 (ψ.comp qn)
    have hf₀_harm : f₀.1 ∈ ρ.symmetricAlgebraHarmonic := by
      rw [ρ.mem_symmetricAlgebraHarmonic_iff_forall_apolarPairing]; intro D hD; classical
      let decomp := DirectSum.decompose (homogeneousSubmodule K (Module.Dual K M)) D
      have hsum : D = ∑ m ∈ decomp.support, (decomp m : SymmetricAlgebra K (Module.Dual K M)) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K (Module.Dual K M)) D]
      rw [hsum, map_sum, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmn : m = n
      · subst hmn; have hDn := ρ.dual.isHomogeneous_symmetricAlgebraHilbertIdeal m hD
        have heval := DFunLike.congr_fun hf₀ (decomp m)
        simp only [homogeneousApolarToDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearMap.flip_apply] at heval
        rw [heval, show qn (decomp m) = 0 from Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hDn),
          map_zero]
      · exact SymmetricAlgebra.apolarPairing_eq_zero_of_ne (decomp m).2 f₀.2 hmn
    refine ⟨⟨f₀.1, hf₀_harm, f₀.2⟩, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨D, hD, hDx⟩ := (mem_quotientPiece_iff _ _).mp x.2
    rw [show x = qn ⟨D, hD⟩ from Subtype.ext hDx.symm]; exact DFunLike.congr_fun hf₀ ⟨D, hD⟩

/-- Over characteristic zero and finite-dimensional $\rho$, `SymmetricAlgebra.apolarPairing` yields
$\mathcal{H}_{G, n}(\rho) \simeq_{K, G} (\mathrm{Coinv}_{K, n}(\rho^\vee))^*$. -/
noncomputable def symmetricAlgebraHarmonicHomogeneousDualEquiv (n : ℕ) :
    (ρ.symmetricAlgebraHarmonicHomogeneous n).Equiv (ρ.dual.coinvariantAlgebraHomogeneous n).dual :=
  (harmonicHomogeneousToDualMap ρ n).ofBijective (harmonicHomogeneousToDualMap_bijective ρ n)

/-- Defining lifted-pairing formula for
`Representation.symmetricAlgebraHarmonicHomogeneousDualEquiv`. -/
theorem symmetricAlgebraHarmonicHomogeneousDualEquiv_def (n : ℕ)
    (f : ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n)) :
    ρ.symmetricAlgebraHarmonicHomogeneousDualEquiv n f =
      ((ρ.dual.symmetricAlgebraHilbertIdeal.restrictScalars K).liftQ
        ((SymmetricAlgebra.apolarPairing K M).flip f.1) fun D hD ↦ by
          rw [LinearMap.mem_ker, LinearMap.flip_apply, SymmetricAlgebra.apolarPairing_apply,
            f.2.1 D hD, map_zero]).comp
        (quotientPiece (homogeneousSubmodule K (Module.Dual K M))
          ρ.dual.symmetricAlgebraHilbertIdeal n).subtype := by rfl

/-- Evaluating `Representation.symmetricAlgebraHarmonicHomogeneousDualEquiv` on the coinvariant
quotient class of $D \in \mathrm{Sym}_K(M^*)$ recovers `SymmetricAlgebra.apolarPairing K M D f`. -/
@[simp, grind =] theorem symmetricAlgebraHarmonicHomogeneousDualEquiv_apply_mk (n : ℕ)
    (f : ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n))
    (D : SymmetricAlgebra K (Module.Dual K M))
    (hD : Ideal.Quotient.mk ρ.dual.symmetricAlgebraHilbertIdeal D ∈ quotientPiece
      (homogeneousSubmodule K (Module.Dual K M)) ρ.dual.symmetricAlgebraHilbertIdeal n) :
    ρ.symmetricAlgebraHarmonicHomogeneousDualEquiv n f
        ⟨Ideal.Quotient.mk ρ.dual.symmetricAlgebraHilbertIdeal D, hD⟩ =
      SymmetricAlgebra.apolarPairing K M D (f : SymmetricAlgebra K M) := by rfl

/-- Over a characteristic-zero field $K$ and finite-dimensional $\rho$ of any group $G$,
$\dim_K \mathcal{H}_{G, n}(\rho) = \dim_K \mathrm{Coinv}_{K, n}(\rho^\vee)$. -/
theorem finrank_symmetricAlgebraHarmonicHomogeneous (n : ℕ) :
    Module.finrank K ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n) =
      Module.finrank K (quotientPiece (homogeneousSubmodule K (Module.Dual K M))
        ρ.dual.symmetricAlgebraHilbertIdeal n) :=
  (ρ.symmetricAlgebraHarmonicHomogeneousDualEquiv n).toLinearEquiv.finrank_eq.trans
    Subspace.dual_finrank_eq
end CharZeroFiniteDim
end Representation

/-! ### 4. Steinberg--Chevalley Orthogonal Harmonic Splitting and Flat Base Change -/
namespace Representation
section InvariantBilinForm
variable {K G M : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (ρ : Representation K G M)
/-- A nondegenerate $G$-invariant bilinear form $B$ induces $\rho \simeq_{K, G} \rho^\vee$. -/
noncomputable def equivDualOfBilinForm {B : LinearMap.BilinForm K M} (hB : B.Nondegenerate)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) : ρ.Equiv ρ.dual :=
  Equiv.mk (B.toDual hB) fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.BilinForm.toDual_def,
      dual_apply, Module.Dual.transpose_apply]; have h := hB_inv g x (ρ g⁻¹ y)
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h

/-- Underlying linear equivalence of `Representation.equivDualOfBilinForm` is `B.toDual hB`. -/
theorem equivDualOfBilinForm_def {B : LinearMap.BilinForm K M} (hB : B.Nondegenerate)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    (ρ.equivDualOfBilinForm hB hB_inv).toLinearEquiv = B.toDual hB := by rfl

/-- Evaluating `ρ.equivDualOfBilinForm hB hB_inv` at `x` returns the linear functional `B x`. -/
@[simp, grind =] theorem equivDualOfBilinForm_apply {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x : M) :
    ρ.equivDualOfBilinForm hB hB_inv x = B x := by rfl

/-- Inverse of `ρ.equivDualOfBilinForm hB hB_inv` agrees with `(B.toDual hB).symm`. -/
@[simp, grind =] theorem equivDualOfBilinForm_symm_apply {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (φ : Module.Dual K M) :
    (ρ.equivDualOfBilinForm hB hB_inv).symm φ = (B.toDual hB).symm φ := by rfl

/-- For nondegenerate $G$-invariant $B$, `SymmetricAlgebra.map K B` maps $I_G(\rho)$ onto
$I_G(\rho^\vee)$. -/
theorem map_symmetricAlgebraHilbertIdeal_of_bilinForm {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    Ideal.map (SymmetricAlgebra.map K B) ρ.symmetricAlgebraHilbertIdeal =
      ρ.dual.symmetricAlgebraHilbertIdeal :=
  Equiv.map_symmetricAlgebraHilbertIdeal (ρ.equivDualOfBilinForm hB hB_inv)

/-- Under nondegenerate $G$-invariant $B$, $\mathrm{Sym}_K(B)(f) \in I_G(\rho^\vee) \iff
f \in I_G(\rho)$. -/
theorem mem_symmetricAlgebraHilbertIdeal_dual_map_iff {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (f : SymmetricAlgebra K M) : SymmetricAlgebra.map K B f ∈ ρ.dual.symmetricAlgebraHilbertIdeal ↔
      f ∈ ρ.symmetricAlgebraHilbertIdeal := by
  let E := SymmetricAlgebra.mapEquiv K (B.toDual hB)
  have hE : SymmetricAlgebra.map K B = E.toAlgHom :=
    (SymmetricAlgebra.mapEquiv_toAlgHom K (B.toDual hB)).symm
  rw [← ρ.map_symmetricAlgebraHilbertIdeal_of_bilinForm hB hB_inv, hE]
  refine ⟨fun hf ↦ ?_, fun hf ↦ Ideal.mem_map_of_mem _ hf⟩
  have h1 := Ideal.mem_map_of_mem E.symm.toAlgHom.toRingHom
    (show E.toAlgHom.toRingHom f ∈
      Ideal.map E.toAlgHom.toRingHom ρ.symmetricAlgebraHilbertIdeal from hf)
  rw [Ideal.map_map] at h1
  have hid : E.symm.toAlgHom.toRingHom.comp E.toAlgHom.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ E.symm_apply_apply x
  have hlhs : E.symm.toAlgHom.toRingHom (E.toAlgHom.toRingHom f) = f := E.symm_apply_apply f
  rwa [hid, Ideal.map_id, hlhs] at h1

/-- Over characteristic zero, nondegenerate $G$-invariant $B$ identifies $\mathcal{H}_G(\rho)$
with the right orthogonal complement of $I_G(\rho)$ under `SymmetricAlgebra.bilinApolarForm B`. -/
theorem symmetricAlgebraHarmonic_eq_orthogonal [CharZero K] {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ρ.symmetricAlgebraHarmonic = (SymmetricAlgebra.bilinApolarForm B).orthogonal
      (ρ.symmetricAlgebraHilbertIdeal.restrictScalars K) := by
  let E := SymmetricAlgebra.mapEquiv K (B.toDual hB); ext h
  rw [mem_symmetricAlgebraHarmonic_iff_forall_apolarPairing, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hh f hf ↦ ?_, fun hh D hD ↦ ?_⟩
  · rw [SymmetricAlgebra.bilinApolarForm_apply]
    exact hh _ ((ρ.mem_symmetricAlgebraHilbertIdeal_dual_map_iff hB hB_inv f).mpr hf)
  · have hE : SymmetricAlgebra.map K B (E.symm D) = D :=
      (SymmetricAlgebra.mapEquiv_apply K (B.toDual hB) _).symm.trans (E.apply_symm_apply D)
    simpa [SymmetricAlgebra.bilinApolarForm_apply, hE] using hh (E.symm D)
      ((ρ.mem_symmetricAlgebraHilbertIdeal_dual_map_iff hB hB_inv (E.symm D)).mp (hE.symm ▸ hD))
end InvariantBilinForm

section SteinbergSplitting
private theorem nondegenerate_of_self_pos {K M : Type*} [Field K] [LinearOrder K] [AddCommGroup M]
    [Module K M] {B : LinearMap.BilinForm K M} (hB_pos : ∀ x ≠ 0, 0 < B x x) : B.Nondegenerate :=
  ⟨fun x hx ↦ by_contra fun hne ↦ (hB_pos x hne).ne' (hx x),
    fun y hy ↦ by_contra fun hne ↦ (hB_pos y hne).ne' (hy y)⟩
variable {K G M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] (ρ : Representation K G M)
private theorem isCompl_hilbertIdeal_harmonic_piece {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (n : ℕ) :
    IsCompl ((ρ.symmetricAlgebraHilbertIdeal.restrictScalars K).comap
        (homogeneousSubmodule K M n).subtype)
      (ρ.symmetricAlgebraHarmonic.comap (homogeneousSubmodule K M n).subtype) := by
  have hB := nondegenerate_of_self_pos hB_pos; let Vn := homogeneousSubmodule K M n
  let Bn : LinearMap.BilinForm K Vn := (SymmetricAlgebra.bilinApolarForm B).restrict Vn
  have hBn_refl : Bn.IsRefl := fun x y hxy ↦
    (SymmetricAlgebra.isSymm_bilinApolarForm hB_symm).eq x.1 y.1 ▸ hxy
  let In : Submodule K Vn := (ρ.symmetricAlgebraHilbertIdeal.restrictScalars K).comap Vn.subtype
  have hHn_eq : ρ.symmetricAlgebraHarmonic.comap Vn.subtype = Bn.orthogonal In := by
    ext x; rw [Submodule.mem_comap, Submodule.coe_subtype,
      ρ.symmetricAlgebraHarmonic_eq_orthogonal hB hB_inv, LinearMap.BilinForm.mem_orthogonal_iff,
      LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hx y hy ↦ hx y.1 hy, fun hx f hf ↦ ?_⟩; classical
    let decomp := DirectSum.decompose (homogeneousSubmodule K M) f
    have hsum : f = ∑ m ∈ decomp.support, (decomp m : SymmetricAlgebra K M) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K M) f]
    rw [hsum, map_sum (SymmetricAlgebra.bilinApolarForm B), LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; by_cases hmn : m = n
    · subst hmn
      exact hx ⟨(decomp m).1, (decomp m).2⟩ (ρ.isHomogeneous_symmetricAlgebraHilbertIdeal m hf)
    · exact SymmetricAlgebra.apolarPairing_eq_zero_of_ne
        (map_mem_homogeneousSubmodule B (decomp m).2) x.2 hmn
  rw [hHn_eq, LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hBn_refl, Submodule.disjoint_def]
  exact fun x hxI hxO ↦ Subtype.ext <|
    (SymmetricAlgebra.bilinApolarForm_self_eq_zero_iff hB_symm hB_pos).mp (hxO x hxI)

/-- **Steinberg's orthogonal harmonic decomposition**: over a strict ordered field $K$ with
$G$-invariant positive-definite symmetric $B$, $I_G(\rho)$ and $\mathcal{H}_G(\rho)$ split. -/
theorem isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    IsCompl (ρ.symmetricAlgebraHilbertIdeal.restrictScalars K) ρ.symmetricAlgebraHarmonic := by
  have hB : B.Nondegenerate := nondegenerate_of_self_pos hB_pos
  refine ⟨Submodule.disjoint_def.mpr fun f hfI hfH ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rw [ρ.symmetricAlgebraHarmonic_eq_orthogonal hB hB_inv,
      LinearMap.BilinForm.mem_orthogonal_iff] at hfH
    exact (SymmetricAlgebra.bilinApolarForm_self_eq_zero_iff hB_symm hB_pos).mp (hfH f hfI)
  · rintro f -; classical
    rw [← DirectSum.sum_support_decompose (homogeneousSubmodule K M) f]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hpiece := (ρ.isCompl_hilbertIdeal_harmonic_piece hB_symm hB_pos hB_inv n).codisjoint.eq_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (hpiece.symm ▸ Submodule.mem_top (x := DirectSum.decompose (homogeneousSubmodule K M) f n))
    rw [← congrArg Subtype.val huv]; exact Submodule.mem_sup.mpr ⟨u.1, hu, v.1, hv, rfl⟩

/-- Restricting the coinvariant quotient projection to $\mathcal{H}_G(\rho)$ yields a canonical
$G$-equivariant isomorphism $\mathcal{H}_G(\rho) \simeq_{K, G} \mathrm{Coinv}_K(\rho)$. -/
noncomputable def symmetricAlgebraHarmonicCoinvariantEquiv {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ρ.symmetricAlgebraHarmonicRep.Equiv ρ.coinvariantAlgebra :=
  let hcompl := ρ.isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic hB_symm hB_pos
    hB_inv; IntertwiningMap.ofBijective
    { toLinearMap := (Ideal.Quotient.mkₐ K ρ.symmetricAlgebraHilbertIdeal).toLinearMap.comp
        ρ.symmetricAlgebraHarmonic.subtype, isIntertwining' := fun g ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, coe_symmetricAlgebraHarmonicRep_apply, coinvariantAlgebra_mk] }
    ⟨fun f₁ f₂ h12 ↦ Subtype.ext <| sub_eq_zero.mp <|
      hcompl.disjoint.le_bot ⟨Ideal.Quotient.eq.mp h12, Submodule.sub_mem _ f₁.2 f₂.2⟩, fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top (x := p))
      refine ⟨⟨v, hv⟩, ?_⟩; change Ideal.Quotient.mk _ v = Ideal.Quotient.mk _ (u + v)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]⟩

/-- Underlying linear map of `Representation.symmetricAlgebraHarmonicCoinvariantEquiv`. -/
theorem symmetricAlgebraHarmonicCoinvariantEquiv_def {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    (ρ.symmetricAlgebraHarmonicCoinvariantEquiv hB_symm hB_pos hB_inv).toLinearMap =
      (Ideal.Quotient.mkₐ K ρ.symmetricAlgebraHilbertIdeal).toLinearMap.comp
        ρ.symmetricAlgebraHarmonic.subtype := by rfl

/-- Evaluating `ρ.symmetricAlgebraHarmonicCoinvariantEquiv` sends `f` to its coinvariant quotient
class. -/
@[simp, grind =] theorem symmetricAlgebraHarmonicCoinvariantEquiv_apply
    {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (f : ρ.symmetricAlgebraHarmonic) :
    ρ.symmetricAlgebraHarmonicCoinvariantEquiv hB_symm hB_pos hB_inv f =
      Ideal.Quotient.mk ρ.symmetricAlgebraHilbertIdeal (f : SymmetricAlgebra K M) := by rfl

/-- Degreewise $G$-equivariant $K$-linear isomorphism
$\mathcal{H}_{G, n}(\rho) \simeq_{K, G} \mathrm{Coinv}_{K, n}(\rho)$ under $G$-invariant $B$. -/
noncomputable def symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (n : ℕ) :
    (ρ.symmetricAlgebraHarmonicHomogeneous n).Equiv (ρ.coinvariantAlgebraHomogeneous n) :=
  let hcompl := ρ.isCompl_hilbertIdeal_harmonic_piece hB_symm hB_pos hB_inv n
  IntertwiningMap.ofBijective
    { toLinearMap := ((Ideal.Quotient.mkₐ K ρ.symmetricAlgebraHilbertIdeal).toLinearMap.comp
        (ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n).subtype).codRestrict _
        fun f ↦ mk_mem_quotientPiece _ _ f.2.2
      isIntertwining' := fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_coinvariantAlgebraHomogeneous_apply]
        change Ideal.Quotient.mk ρ.symmetricAlgebraHilbertIdeal
            (ρ.symmetricAlgebraHarmonicHomogeneous n g f : SymmetricAlgebra K M) =
          ρ.coinvariantAlgebra g (Ideal.Quotient.mk ρ.symmetricAlgebraHilbertIdeal f.1)
        rw [coe_symmetricAlgebraHarmonicHomogeneous_apply, coinvariantAlgebra_mk] }
    ⟨fun f₁ f₂ h12 ↦ Subtype.ext <| sub_eq_zero.mp <| congrArg Subtype.val <|
      hcompl.disjoint.le_bot (x := ⟨f₁.1 - f₂.1, Submodule.sub_mem _ f₁.2.2 f₂.2.2⟩)
        ⟨Ideal.Quotient.eq.mp (congrArg Subtype.val h12), Submodule.sub_mem _ f₁.2.1 f₂.2.1⟩,
    fun y ↦ by
      obtain ⟨p, hp, hpy⟩ := (mem_quotientPiece_iff _ _).mp y.2
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top (x := (⟨p, hp⟩ :
          homogeneousSubmodule K M n)))
      refine ⟨⟨v.1, hv, v.2⟩, Subtype.ext ?_⟩; change Ideal.Quotient.mk _ v.1 = y.1
      have hpuv : u.1 + v.1 = p := congrArg Subtype.val huv
      have hu0 : Ideal.Quotient.mk ρ.symmetricAlgebraHilbertIdeal u.1 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hu
      rw [← hpy, ← hpuv, map_add, hu0, zero_add]⟩

/-- Underlying linear map of
`Representation.symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv`. -/
theorem symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv_def {B : LinearMap.BilinForm K M}
    (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (n : ℕ) :
    (ρ.symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv hB_symm hB_pos hB_inv n).toLinearMap =
      ((Ideal.Quotient.mkₐ K ρ.symmetricAlgebraHilbertIdeal).toLinearMap.comp
        (ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n).subtype).codRestrict _
        fun f ↦ mk_mem_quotientPiece _ _ f.2.2 := by rfl

/-- Coercing `ρ.symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv` to the coinvariant algebra
returns the quotient class of `f`. -/
@[simp, grind =] theorem coe_symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv_apply
    {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (n : ℕ)
    (f : ↥(ρ.symmetricAlgebraHarmonic ⊓ homogeneousSubmodule K M n)) :
    (ρ.symmetricAlgebraHarmonicHomogeneousCoinvariantEquiv hB_symm hB_pos hB_inv n f :
        SymmetricAlgebra K M ⧸ ρ.symmetricAlgebraHilbertIdeal) =
      Ideal.Quotient.mk ρ.symmetricAlgebraHilbertIdeal (f : SymmetricAlgebra K M) := by rfl

/-- **Chevalley's harmonic tensor-product decomposition**: for finite $G$ and flat invariants,
$\mathrm{Sym}_K(M)$ is a base change of $\mathcal{H}_G(\rho)$ along $\mathrm{Sym}_K(M)^G$. -/
theorem isBaseChange_subtype_symmetricAlgebraHarmonic [Finite G]
    [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)]
    {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    IsBaseChange ρ.symmetricAlgebraInvariants ρ.symmetricAlgebraHarmonic.subtype :=
  ρ.isBaseChange_subtype_of_isHomogeneous_isCompl ρ.symmetricAlgebraHarmonic
    ρ.isHomogeneous_symmetricAlgebraHarmonic
    (ρ.isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic hB_symm hB_pos hB_inv)

/-- When $G$ is finite, $\rho$ is faithful, and $\mathrm{Sym}_K(M)$ is flat over
$\mathrm{Sym}_K(M)^G$, the harmonic module $\mathcal{H}_G(\rho)$ has $K$-dimension $|G|$. -/
theorem finrank_symmetricAlgebraHarmonic_of_flat [Finite G]
    [Module.Flat ρ.symmetricAlgebraInvariants (SymmetricAlgebra K M)]
    {B : LinearMap.BilinForm K M} (hB_symm : B.IsSymm) (hB_pos : ∀ x ≠ 0, 0 < B x x)
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hρ : Function.Injective ρ) :
    Module.finrank K ρ.symmetricAlgebraHarmonic = Nat.card G :=
  (ρ.symmetricAlgebraHarmonicCoinvariantEquiv hB_symm hB_pos hB_inv).toLinearEquiv.finrank_eq.trans
    (ρ.finrank_quotient_symmetricAlgebraHilbertIdeal_of_flat hρ)
end SteinbergSplitting

/-! ### 5. Non-Vacuity Witnesses over $\mathbb{Q}$ and Characteristic-$2$ Modular Obstruction -/
section Witnesses
/-- For `ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)` on $\mathbb{Q}$, $\iota(1)$ is
$G$-harmonic. -/
theorem ι_one_mem_symmetricAlgebraHarmonic_cyclicTwoSign :
    SymmetricAlgebra.ι ℚ ℚ 1 ∈
      (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).symmetricAlgebraHarmonic := by
  rw [mem_symmetricAlgebraHarmonic_iff_hilbertIdeal_le_apolarAnnihilator,
    symmetricAlgebraHilbertIdeal_eq_span, Ideal.span_le]
  rintro D ⟨hDinv, d, hdpos, hDd⟩
  rw [SetLike.mem_coe, SymmetricAlgebra.mem_apolarAnnihilator_singleton_iff]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hdpos) with rfl | hd2
  · obtain ⟨φ, rfl⟩ : ∃ φ, SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ) φ = D :=
      ⟨homogeneousSubmoduleOneEquiv ℚ (Module.Dual ℚ ℚ) ⟨D, hDd⟩,
        ι_homogeneousSubmoduleOneEquiv_apply ℚ (Module.Dual ℚ ℚ) ⟨D, hDd⟩⟩
    have hval := DFunLike.congr_fun
      (((ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).dual.ι_mem_symmetricAlgebraInvariants_iff
        φ).mp hDinv (Multiplicative.ofAdd 1)) 1
    have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
    simp only [dual_apply, hinv, Module.Dual.transpose_apply, LinearMap.comp_apply,
      ofLinearCharacter_apply, TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one,
      neg_one_mul, map_neg] at hval
    have hφ1 : φ 1 = (0 : Module.Dual ℚ ℚ) 1 := by simp; linarith
    rw [LinearMap.ext_ring hφ1, map_zero, map_zero, LinearMap.zero_apply]
  · exact SymmetricAlgebra.apolarAction_eq_zero_of_lt hDd (ι_mem_homogeneousSubmodule ℚ ℚ 1) hd2

/-- For `ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)` on $\mathbb{Q}$,
$\iota(1)^2 \notin \mathcal{H}_G(\rho)$. -/
theorem ι_one_sq_not_mem_symmetricAlgebraHarmonic_cyclicTwoSign :
    (SymmetricAlgebra.ι ℚ ℚ 1) ^ 2 ∉
      (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).symmetricAlgebraHarmonic := by
  let ρ := ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)
  have hne1 : SymmetricAlgebra.ι ℚ ℚ 1 ≠ 0 := fun h0 ↦
    one_ne_zero (SymmetricAlgebra.ι_injective ℚ ℚ (h0.trans (map_zero _).symm))
  have hinv : (SymmetricAlgebra.ι ℚ ℚ 1) ^ 2 ∈ ρ.symmetricAlgebraInvariants := by
    rw [mem_symmetricAlgebraInvariants]; intro g
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [ρ, symmetricAlgebra_apply]
  have hirr : (SymmetricAlgebra.ι ℚ ℚ 1) ^ 2 ∈
      HomogeneousIdeal.irrelevant (homogeneousSubmodule ℚ ℚ) := by
    rw [mem_irrelevant_iff_algebraMapInv_eq_zero, map_pow, SymmetricAlgebra.algebraMapInv_ι,
      zero_pow two_ne_zero]
  have hcompl := ρ.isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic
    (B := LinearMap.mul ℚ ℚ) ⟨fun x y ↦ mul_comm x y⟩ (fun x hx ↦ mul_self_pos.mpr hx)
    (fun g x y ↦ by rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;> simp [ρ])
  exact fun hharm ↦ pow_ne_zero 2 hne1
    (hcompl.disjoint.le_bot ⟨ρ.mem_symmetricAlgebraHilbertIdeal_of_mem hinv hirr, hharm⟩)

/-- Non-vacuity and non-tautology witness over $\mathbb{Q}$ for
`ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)`. -/
theorem exists_mem_and_not_mem_symmetricAlgebraHarmonic_cyclicTwoSign :
    (∃ f : SymmetricAlgebra ℚ ℚ, f ≠ 0 ∧
      f ∈ (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).symmetricAlgebraHarmonic) ∧
      (∃ f : SymmetricAlgebra ℚ ℚ, f ≠ 0 ∧
        f ∉ (ofLinearCharacter (TauCeti.cyclicTwoSign ℚˣ)).symmetricAlgebraHarmonic) := by
  have hne1 : SymmetricAlgebra.ι ℚ ℚ 1 ≠ 0 := fun h0 ↦
    one_ne_zero (SymmetricAlgebra.ι_injective ℚ ℚ (h0.trans (map_zero _).symm))
  exact ⟨⟨SymmetricAlgebra.ι ℚ ℚ 1, hne1, ι_one_mem_symmetricAlgebraHarmonic_cyclicTwoSign⟩,
    ⟨(SymmetricAlgebra.ι ℚ ℚ 1) ^ 2, pow_ne_zero 2 hne1,
      ι_one_sq_not_mem_symmetricAlgebraHarmonic_cyclicTwoSign⟩⟩

/-- Over $\mathbb{F}_2$, $\iota(1, 0)^2 + \iota(0, 1)^2$ is nonzero. -/
theorem zmodTwoSwapRep_sq_sum_ne_zero : SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (1, 0) ^ 2 +
      SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (0, 1) ^ 2 ≠ 0 := fun h0 ↦ by
  have hfst := congrArg
    (SymmetricAlgebra.map (ZMod 2) (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))) h0
  simp only [map_add, map_pow, SymmetricAlgebra.map_apply_ι, LinearMap.fst_apply, map_zero,
    zero_pow two_ne_zero, add_zero] at hfst
  exact SymmetricAlgebra.ι_one_sq_zmod_two_ne_zero hfst

/-- Over $\mathbb{F}_2$, $\iota(1, 0)^2 + \iota(0, 1)^2 \in I_{C_2}(\rho)$ for
`zmodTwoSwapRep (ZMod 2)`. -/
theorem zmodTwoSwapRep_sq_sum_mem_symmetricAlgebraHilbertIdeal :
    SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (1, 0) ^ 2 +
        SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (0, 1) ^ 2 ∈
      (zmodTwoSwapRep (ZMod 2)).symmetricAlgebraHilbertIdeal := by
  refine (zmodTwoSwapRep (ZMod 2)).mem_symmetricAlgebraHilbertIdeal_of_mem ?_ ?_
  · rw [mem_symmetricAlgebraInvariants]; intro g
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
    · rw [map_one, one_apply_eq_self]
    · simp only [symmetricAlgebra_apply, map_add, map_pow, SymmetricAlgebra.map_apply_ι,
        zmodTwoSwapRep_ofAdd_one_apply]; exact add_comm _ _
  · rw [mem_irrelevant_iff_algebraMapInv_eq_zero, map_add, map_pow, map_pow,
      SymmetricAlgebra.algebraMapInv_ι, SymmetricAlgebra.algebraMapInv_ι, zero_pow two_ne_zero,
      add_zero]

private theorem apolarAction_sq_zmod_two (v : ZMod 2 × ZMod 2)
    (D : SymmetricAlgebra (ZMod 2) (Module.Dual (ZMod 2) (ZMod 2 × ZMod 2))) :
    SymmetricAlgebra.apolarAction (ZMod 2) (ZMod 2 × ZMod 2) D
        (SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) v ^ 2) =
      SymmetricAlgebra.algebraMapInv D • SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) v ^ 2 := by
  induction D using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | ι φ =>
    have hp : SymmetricAlgebra.pderiv φ
        (SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) v ^ 2) = 0 := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_ofNat]
      exact zero_smul (ZMod 2) _
    rw [SymmetricAlgebra.apolarAction_ι_apply, hp, SymmetricAlgebra.algebraMapInv_ι, zero_smul]
  | add A B hA hB => rw [map_add, LinearMap.add_apply, hA, hB, map_add, add_smul]
  | mul A B hA hB =>
    rw [SymmetricAlgebra.apolarAction_mul_apply, hB, map_smul, hA, smul_smul, map_mul, mul_comm]

/-- Over $\mathbb{F}_2$, $\iota(1, 0)^2 + \iota(0, 1)^2 \in \mathcal{H}_{C_2}(\rho)$ for
`zmodTwoSwapRep (ZMod 2)`. -/
theorem zmodTwoSwapRep_sq_sum_mem_symmetricAlgebraHarmonic :
    SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (1, 0) ^ 2 +
        SymmetricAlgebra.ι (ZMod 2) (ZMod 2 × ZMod 2) (0, 1) ^ 2 ∈
      (zmodTwoSwapRep (ZMod 2)).symmetricAlgebraHarmonic := by
  rw [mem_symmetricAlgebraHarmonic]; intro D hD
  have hirr : SymmetricAlgebra.algebraMapInv D = 0 := mem_irrelevant_iff_algebraMapInv_eq_zero.mp
    ((zmodTwoSwapRep (ZMod 2)).dual.symmetricAlgebraHilbertIdeal_le_irrelevant hD)
  rw [map_add, apolarAction_sq_zmod_two, apolarAction_sq_zmod_two, hirr, zero_smul, zero_smul,
    add_zero]

/-- **Characteristic-$2$ modular obstruction**: for `Representation.zmodTwoSwapRep (ZMod 2)` over
$\mathbb{F}_2$, $I_{C_2}(\rho)$ and $\mathcal{H}_{C_2}(\rho)$ are not complementary subspaces. -/
theorem not_isCompl_symmetricAlgebraHilbertIdeal_symmetricAlgebraHarmonic_zmodTwoSwapRep :
    ¬ IsCompl ((zmodTwoSwapRep (ZMod 2)).symmetricAlgebraHilbertIdeal.restrictScalars (ZMod 2))
      (zmodTwoSwapRep (ZMod 2)).symmetricAlgebraHarmonic := fun hcompl ↦
  zmodTwoSwapRep_sq_sum_ne_zero <| hcompl.disjoint.le_bot
    ⟨zmodTwoSwapRep_sq_sum_mem_symmetricAlgebraHilbertIdeal,
      zmodTwoSwapRep_sq_sum_mem_symmetricAlgebraHarmonic⟩
end Witnesses
end Representation
