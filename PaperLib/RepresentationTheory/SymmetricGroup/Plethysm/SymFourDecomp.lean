module

public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Symmetric.Four.Basic
public import TauCeti.RepresentationTheory.SymmetricPower

import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Prod
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RepresentationTheory.Augmentation.Basic
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Character
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Tensor.Square

/-!
# Exterior Plethysm and Representation Decompositions of $S_4$

Sign-representation multiplicity, character and equivariant decomposition identities for tensor,
exterior, and symmetric powers of the five irreducible representations and permutation
representation of $S_4 = \mathrm{Equiv.Perm}(\mathrm{Fin}\ 4)$, and arbitrary-rank
sign-multiplicity formulas for $k^r \oplus V_{\mathrm{std}}$ and $k^{m-4} \oplus k^4$.

## Main declarations

* `PaperLib.ExteriorPlethysm.signMultiplicity`: multiplicity of the sign representation in an
  $S_4$-representation.
* `PaperLib.ExteriorPlethysm.sym4Triv`, `PaperLib.ExteriorPlethysm.sym4Std`,
  `PaperLib.ExteriorPlethysm.sym4TwoDim`, `PaperLib.ExteriorPlethysm.sym4SignStd`,
  `PaperLib.ExteriorPlethysm.sym4Sign`: the five irreducible representations of $S_4$.
* `PaperLib.ExteriorPlethysm.sym4Perm`, `PaperLib.ExteriorPlethysm.sym4FunPerm`,
  `PaperLib.ExteriorPlethysm.sym4Sl`: the permutation representation of $S_4$ and its
  traceless adjoint subrepresentation $\mathfrak{sl}_4$.
* `PaperLib.ExteriorPlethysm.char_exteriorPower_prod`,
  `PaperLib.ExteriorPlethysm.char_symmetricSquare_prod`: character formulas for exterior
  powers and symmetric squares of direct-product representations.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, vol. 129, Springer, 2004, `doi:10.1007/978-1-4612-0979-9`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics, vol. 203, Springer-Verlag, New York,
  2001, `doi:10.1007/978-1-4757-6804-6`.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics,
  vol. 42, Springer-Verlag, New York, 1977, `doi:10.1007/978-1-4684-9458-7`.
-/

public section

namespace PaperLib.ExteriorPlethysm

open Equiv Module TauCeti
open scoped BigOperators DirectSum TensorProduct

/-! ### 1. Sign-Representation Multiplicity -/

section SignMultiplicity

/-- Multiplicity of the sign representation `ofLinearCharacter (signLinearCharacter k (Fin 4))`
in a representation `ρ` of `Equiv.Perm (Fin 4)`. -/
noncomputable def signMultiplicity {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (Perm (Fin 4)) V) : ℕ :=
  Module.finrank k (Representation.IntertwiningMap
    (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) ρ)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.signMultiplicity`. -/
theorem signMultiplicity_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (Perm (Fin 4)) V) :
    signMultiplicity ρ = Module.finrank k (Representation.IntertwiningMap
      (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) ρ) := (rfl)

/-- Sign multiplicity is invariant under equivalence of representations. -/
theorem signMultiplicity_eq_of_equiv {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k (Perm (Fin 4)) V}
    {σ : Representation k (Perm (Fin 4)) W} (e : ρ.Equiv σ) :
    signMultiplicity ρ = signMultiplicity σ := by
  let ψ :
      Representation.IntertwiningMap
        (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) ρ ≃ₗ[k]
      Representation.IntertwiningMap
        (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) σ :=
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun g ↦ e.symm.toIntertwiningMap.comp g
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp }
  exact ψ.finrank_eq

/-- A representation on a subsingleton space has sign multiplicity `0`. -/
theorem signMultiplicity_eq_zero_of_subsingleton {k V : Type*} [CommRing k] [Nontrivial k]
    [AddCommGroup V] [Module k V] [Subsingleton V] (ρ : Representation k (Perm (Fin 4)) V) :
    signMultiplicity ρ = 0 := by
  have : Subsingleton (Representation.IntertwiningMap
      (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) ρ) :=
    ⟨fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  exact Module.finrank_zero_of_subsingleton

private noncomputable def intertwiningMapProdEquiv {k G U V W : Type*} [CommRing k] [Monoid G]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (τ : Representation k G U) (ρ : Representation k G V) (σ : Representation k G W) :
    Representation.IntertwiningMap τ (ρ.prod σ) ≃ₗ[k]
      Representation.IntertwiningMap τ ρ × Representation.IntertwiningMap τ σ where
  toFun f := ((Representation.IntertwiningMap.fst k ρ σ).comp f,
    (Representation.IntertwiningMap.snd k ρ σ).comp f)
  invFun p := p.1.prod p.2
  map_add' _ _ := Prod.ext (by ext; simp) (by ext; simp)
  map_smul' _ _ := Prod.ext (by ext; simp) (by ext; simp)
  left_inv _ := Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  right_inv _ := Prod.ext
    (Representation.IntertwiningMap.fst_prod _ _) (Representation.IntertwiningMap.snd_prod _ _)

/-- Sign multiplicity is additive on products of finite-dimensional representations. -/
@[simp]
theorem signMultiplicity_prod {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k (Perm (Fin 4)) V) (σ : Representation k (Perm (Fin 4)) W) :
    signMultiplicity (ρ.prod σ) = signMultiplicity ρ + signMultiplicity σ := by
  rw [signMultiplicity_def, signMultiplicity_def, signMultiplicity_def,
    (intertwiningMapProdEquiv _ ρ σ).finrank_eq, Module.finrank_prod]

private noncomputable def intertwiningMapDirectSumEquiv {k G ι U : Type*} {V : ι → Type*}
    [CommRing k] [Monoid G] [Fintype ι] [AddCommGroup U] [Module k U]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (τ : Representation k G U) (ρ : ∀ i, Representation k G (V i)) :
    Representation.IntertwiningMap τ (Representation.directSum ρ) ≃ₗ[k]
      ∀ i, Representation.IntertwiningMap τ (ρ i) := by
  classical
  let e := DirectSum.linearEquivFunOnFintype k ι V
  have he (g : G) (x : ⨁ i, V i) (i : ι) :
      e (Representation.directSum ρ g x) i = ρ i g (e x i) := by
    simp [e, Representation.directSum_apply]
  refine
    { toFun := fun f i ↦
        { toLinearMap := (LinearMap.proj i).comp (e.toLinearMap.comp f.toLinearMap)
          isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
            simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
            rw [Representation.IntertwiningMap.coe_toLinearMap, f.isIntertwining, he] }
      invFun := fun f ↦
        { toLinearMap := e.symm.toLinearMap.comp (LinearMap.pi fun i ↦ (f i).toLinearMap)
          isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
            apply e.injective; ext i
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
            rw [he]; simp [Representation.IntertwiningMap.isIntertwining] }
      left_inv := fun _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by
        apply e.injective; ext; simp
      right_inv := fun _ ↦ funext fun _ ↦ Representation.IntertwiningMap.ext <|
        LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ Representation.IntertwiningMap.ext <|
        LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ Representation.IntertwiningMap.ext <|
        LinearMap.ext fun _ ↦ by simp }

/-- Sign multiplicity is additive on finite direct sums of finite-dimensional representations. -/
@[simp]
theorem signMultiplicity_directSum {k ι : Type*} {V : ι → Type*} [Field k] [Fintype ι]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k (Perm (Fin 4)) (V i)) :
    signMultiplicity (Representation.directSum ρ) = ∑ i, signMultiplicity (ρ i) := by
  classical
  rw [signMultiplicity_def, (intertwiningMapDirectSumEquiv _ ρ).finrank_eq,
    Module.finrank_pi_fintype]
  rfl

/-- Exact character formula for `signMultiplicity` whenever `24 ≠ 0` in `k`. -/
theorem twentyFour_mul_signMultiplicity_of_ne_zero {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (h24 : (24 : k) ≠ 0)
    (ρ : Representation k (Perm (Fin 4)) V) :
    24 * (signMultiplicity ρ : k) = ∑ σ : Perm (Fin 4), (Perm.sign σ : k) * ρ.character σ := by
  have hcard : (Nat.card (Perm (Fin 4)) : k) = 24 := by rw [Nat.card_perm, Nat.card_fin]; norm_num
  let : Invertible (Nat.card (Perm (Fin 4)) : k) := invertibleOfNonzero (hcard ▸ h24)
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))) ρ
  rw [hcard, ← signMultiplicity_def] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ h24, one_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Representation.char_ofLinearCharacter, coe_signLinearCharacter_apply, ← Perm.sign_inv σ,
    Perm.sign_inv, mul_comm]

/-- Exact character formula for `signMultiplicity` over a field of characteristic zero. -/
theorem twentyFour_mul_signMultiplicity {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin 4)) V) :
    24 * (signMultiplicity ρ : k) = ∑ σ : Perm (Fin 4), (Perm.sign σ : k) * ρ.character σ :=
  twentyFour_mul_signMultiplicity_of_ne_zero (by norm_num) ρ

private lemma card_classFinset_symmetricGroupFourClassData_eq (j : SymmetricGroupFourClassIndex) :
    (symmetricGroupFourClassData.classFinset j).card =
      (![1, 6, 3, 8, 6] : Fin 5 → ℕ) (j.cast numClasses_symmetricGroupFourClassData) := by
  have h := congrArg (·[j.val]?) card_classFinset_symmetricGroupFourClassData
  have hlen : j.val < symmetricGroupFourClassData.classes.length := by
    rw [symmetricGroupFourClassData.length_classes]; exact j.isLt
  have hj5 : j.val < ([1, 6, 3, 8, 6] : List ℕ).length :=
    lt_of_lt_of_eq j.isLt (by rw [numClasses_symmetricGroupFourClassData]; rfl)
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hj5] at h
  simp only [Option.map_some, Option.some.injEq, symmetricGroupFourClassData.getElem_classes] at h
  have hjfin : (⟨j.val, hlen.trans_eq symmetricGroupFourClassData.length_classes⟩ :
      SymmetricGroupFourClassIndex) = j := Fin.ext rfl
  rw [hjfin] at h; rw [h]; fin_cases j <;> rfl

/-- Reduction of `∑ σ, sign(σ) * χ_ρ(σ)` to the five conjugacy classes of `S₄`. -/
theorem sum_sign_mul_char_eq_sum_classData {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (Perm (Fin 4)) V) :
    ∑ σ : Perm (Fin 4), (Perm.sign σ : k) * ρ.character σ =
      ∑ j : SymmetricGroupFourClassIndex,
        ((![1, 6, 3, 8, 6] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData)) *
          (Perm.sign (symmetricGroupFourClassData.rep j) : k) *
          ρ.character (symmetricGroupFourClassData.rep j) := by
  let f : ClassFunction k (Perm (Fin 4)) :=
    ⟨fun σ ↦ (Perm.sign σ : k) * ρ.character σ, ClassFunction.mem_iff.mpr fun g h ↦ by
      simp only [Representation.char_conj, map_mul, map_inv]
      congr 1; rw [mul_comm (Perm.sign h * Perm.sign g), ← mul_assoc]; simp⟩
  have hf : ∑ σ : Perm (Fin 4), (Perm.sign σ : k) * ρ.character σ =
      ∑ σ : Perm (Fin 4), f.1 σ := rfl
  rw [hf, ClassFunction.sum_eq_sum_conjClasses f]
  refine (Fintype.sum_equiv symmetricGroupFourClassData.equivConjClasses _ _ fun j ↦ ?_).symm
  rw [symmetricGroupFourClassData.equivConjClasses_apply,
    ← symmetricGroupFourClassData.card_classFinset j,
    card_classFinset_symmetricGroupFourClassData_eq,
    symmetricGroupFourClassData.classOf_eq_mk, ClassFunction.toConjClasses_mk]
  have hcast : ((![1, 6, 3, 8, 6] : Fin 5 → ℕ)
      (j.cast numClasses_symmetricGroupFourClassData) : k) =
      (![1, 6, 3, 8, 6] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
    fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]
  rw [hcast, mul_assoc]

/-- Conjugacy-class character formula for `signMultiplicity` over a field of characteristic zero. -/
theorem twentyFour_mul_signMultiplicity_eq_sum_classData {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin 4)) V) :
    24 * (signMultiplicity ρ : k) =
      ∑ j : SymmetricGroupFourClassIndex,
        ((![1, 6, 3, 8, 6] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData)) *
          (Perm.sign (symmetricGroupFourClassData.rep j) : k) *
          ρ.character (symmetricGroupFourClassData.rep j) :=
  (twentyFour_mul_signMultiplicity ρ).trans (sum_sign_mul_char_eq_sum_classData ρ)

/-- Sign multiplicity is determined by the character in characteristic zero. -/
theorem signMultiplicity_eq_of_character_eq {k V W : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k (Perm (Fin 4)) V} {σ : Representation k (Perm (Fin 4)) W}
    (h : ρ.character = σ.character) : signMultiplicity ρ = signMultiplicity σ := by
  have h24 : (24 : k) * (signMultiplicity ρ : k) = 24 * (signMultiplicity σ : k) := by
    rw [twentyFour_mul_signMultiplicity, twentyFour_mul_signMultiplicity, h]
  exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h24)

private lemma coe_sign_rep_eq {k : Type*} [Field k] (j : SymmetricGroupFourClassIndex) :
    (Perm.sign (symmetricGroupFourClassData.rep j) : k) =
      (![1, -1, 1, 1, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  simpa [coe_signLinearCharacter_apply] using
    coe_signLinearCharacter_symmetricGroupFourClassData_rep (k := k) j

private lemma signMultiplicity_eq_of_rep_vals {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin 4)) V) (c₀ c₁ c₂ c₃ c₄ : k) (n : ℕ)
    (hvals : ∀ j : SymmetricGroupFourClassIndex,
      ρ.character (symmetricGroupFourClassData.rep j) =
        (![c₀, c₁, c₂, c₃, c₄] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData))
    (hsum : c₀ - 6 * c₁ + 3 * c₂ + 8 * c₃ - 6 * c₄ = 24 * (n : k)) :
    signMultiplicity ρ = n := by
  have h24 := twentyFour_mul_signMultiplicity_eq_sum_classData ρ
  have hrew : ∑ j : SymmetricGroupFourClassIndex,
      ((![1, 6, 3, 8, 6] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData)) *
        (Perm.sign (symmetricGroupFourClassData.rep j) : k) *
        ρ.character (symmetricGroupFourClassData.rep j) =
      ∑ i : Fin 5, (![1, 6, 3, 8, 6] : Fin 5 → k) i * (![1, -1, 1, 1, -1] : Fin 5 → k) i *
        (![c₀, c₁, c₂, c₃, c₄] : Fin 5 → k) i := by
    refine Fintype.sum_equiv (finCongr numClasses_symmetricGroupFourClassData) _ _ fun j ↦ ?_
    rw [coe_sign_rep_eq, hvals]; rfl
  rw [hrew, Fin.sum_univ_five] at h24
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h24
  exact Nat.cast_injective
    (mul_left_cancel₀ (a := (24 : k)) (by norm_num) (by rw [h24, ← hsum]; ring))

end SignMultiplicity

/-! ### 2. The Five Irreducibles, Permutation Representation, and `sl₄` -/

section Irreducibles

/-- The trivial one-dimensional representation `[4]` of `S₄`. -/
noncomputable def sym4Triv (k : Type*) [CommSemiring k] : Representation k (Perm (Fin 4)) k :=
  Representation.trivial k (Perm (Fin 4)) k

/-- The three-dimensional standard representation `[3, 1]` of `S₄`. -/
noncomputable def sym4Std (k : Type*) [CommSemiring k] :
    Representation k (Perm (Fin 4))
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule :=
  standardRepresentation k (Fin 4)

/-- The two-dimensional irreducible representation `[2, 2]` of `S₄`. -/
noncomputable def sym4TwoDim (k : Type*) [CommRing k] :
    Representation k (Perm (Fin 4))
      (augmentationSubrepresentation k (Perm (Fin 3)) (Fin 3)).toSubmodule :=
  symmetricGroupFourTwoDimensionalRepresentation k

/-- The sign-twisted standard representation `[2, 1, 1]` of `S₄`. -/
noncomputable def sym4SignStd (k : Type*) [CommRing k] :
    Representation k (Perm (Fin 4))
      (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule :=
  Representation.charTwist (signLinearCharacter k (Fin 4)) (standardRepresentation k (Fin 4))

/-- The one-dimensional sign representation `[1^4]` of `S₄`. -/
noncomputable def sym4Sign (k : Type*) [CommRing k] : Representation k (Perm (Fin 4)) k :=
  Representation.ofLinearCharacter (signLinearCharacter k (Fin 4))

/-- The four-dimensional permutation representation `k[Fin 4]` of `S₄`. -/
noncomputable def sym4Perm (k : Type*) [CommSemiring k] :
    Representation k (Perm (Fin 4)) (MonoidAlgebra k (Fin 4)) :=
  Representation.ofMulAction k (Perm (Fin 4)) (Fin 4)

/-- The four-dimensional coordinate permutation representation of `S₄` on `Fin 4 → k`. -/
def sym4FunPerm (k : Type*) [CommSemiring k] : Representation k (Perm (Fin 4)) (Fin 4 → k) where
  toFun σ := { toFun := fun v i ↦ v (σ⁻¹ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; simp [mul_inv_rev]

/-- The traceless endomorphism subrepresentation `sl₄` inside `End_k(k[Fin 4])`. -/
noncomputable def sym4SlSubrep (k : Type*) [CommRing k] :
    Subrepresentation (Representation.linHom (sym4Perm k) (sym4Perm k)) where
  toSubmodule := LinearMap.ker (LinearMap.trace k (MonoidAlgebra k (Fin 4)))
  apply_mem_toSubmodule g f hf := by
    change LinearMap.trace k _ ((sym4Perm k g) ∘ₗ f ∘ₗ (sym4Perm k g⁻¹)) = 0
    rw [LinearMap.mem_ker] at hf
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      show (sym4Perm k g⁻¹).comp (sym4Perm k g) = LinearMap.id from by ext; simp,
      LinearMap.comp_id, hf]

/-- The adjoint `S₄`-representation `sl₄` on traceless endomorphisms of `k[Fin 4]`. -/
noncomputable def sym4Sl (k : Type*) [CommRing k] :
    Representation k (Perm (Fin 4)) (sym4SlSubrep k).toSubmodule :=
  (sym4SlSubrep k).toRepresentation

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4Triv`. -/
theorem sym4Triv_def (k : Type*) [CommSemiring k] :
    sym4Triv k = Representation.trivial k (Perm (Fin 4)) k := (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4Std`. -/
theorem sym4Std_def (k : Type*) [CommSemiring k] :
    sym4Std k = standardRepresentation k (Fin 4) := (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4TwoDim`. -/
theorem sym4TwoDim_def (k : Type*) [CommRing k] :
    sym4TwoDim k = symmetricGroupFourTwoDimensionalRepresentation k := (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4SignStd`. -/
theorem sym4SignStd_def (k : Type*) [CommRing k] :
    sym4SignStd k =
      Representation.charTwist (signLinearCharacter k (Fin 4)) (standardRepresentation k (Fin 4)) :=
  (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4Sign`. -/
theorem sym4Sign_def (k : Type*) [CommRing k] :
    sym4Sign k = Representation.ofLinearCharacter (signLinearCharacter k (Fin 4)) := (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4Perm`. -/
theorem sym4Perm_def (k : Type*) [CommSemiring k] :
    sym4Perm k = Representation.ofMulAction k (Perm (Fin 4)) (Fin 4) := (rfl)

/-- Pointwise evaluation of `PaperLib.ExteriorPlethysm.sym4FunPerm`. -/
@[simp]
theorem sym4FunPerm_apply (k : Type*) [CommSemiring k] (σ : Perm (Fin 4))
    (v : Fin 4 → k) (i : Fin 4) : sym4FunPerm k σ v i = v (σ⁻¹ i) := (rfl)

/-- Unfolding identity for `PaperLib.ExteriorPlethysm.sym4Sl`. -/
theorem sym4Sl_def (k : Type*) [CommRing k] :
    sym4Sl k = (sym4SlSubrep k).toRepresentation := (rfl)

/-- Explicit equivariant equivalence between `sym4Perm k` and `sym4FunPerm k`. -/
noncomputable def sym4PermEquivFunPerm (k : Type*) [CommSemiring k] :
    (sym4Perm k).Equiv (sym4FunPerm k) :=
  Representation.Equiv.mk
    ((MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k (Fin 4)))
    fun σ ↦ by
      refine MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <| funext fun i ↦ ?_
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        MonoidAlgebra.lsingle_apply]
      rw [sym4Perm_def, Representation.ofMulAction_single, sym4FunPerm_apply]
      simp only [Equiv.Perm.smul_def, MonoidAlgebra.coeffLinearEquiv_apply,
        Finsupp.linearEquivFunOnFinite_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Equiv.Perm.inv_def]
      by_cases h : x = σ.symm i
      · subst h; simp
      · simp [h, show σ x ≠ i from fun hx ↦ h (by rw [← hx, Equiv.symm_apply_apply])]

section IrreducibleInstances

variable {k : Type*} [Field k]

instance instIsIrreducibleSym4Triv : (sym4Triv k).IsIrreducible := by
  rw [sym4Triv_def]; exact Representation.isIrreducible_trivial_self

instance instIsIrreducibleSym4Sign : (sym4Sign k).IsIrreducible := by
  rw [sym4Sign_def]; exact Representation.isIrreducible_ofLinearCharacter _

theorem isIrreducible_sym4Std (h2 : (2 : k) ≠ 0) : (sym4Std k).IsIrreducible := by
  rw [sym4Std_def]
  refine isIrreducible_standardRepresentation (by decide) (Or.inr ?_)
  have h4 : (4 : k) = 2 * 2 := by norm_num
  simpa [h4] using mul_ne_zero h2 h2

theorem isIrreducible_sym4TwoDim (h3 : (3 : k) ≠ 0) : (sym4TwoDim k).IsIrreducible := by
  rw [sym4TwoDim_def]; exact isIrreducible_symmetricGroupFourTwoDimensionalRepresentation h3

theorem isIrreducible_sym4SignStd (h2 : (2 : k) ≠ 0) : (sym4SignStd k).IsIrreducible := by
  rw [sym4SignStd_def]
  have : (standardRepresentation k (Fin 4)).IsIrreducible := isIrreducible_sym4Std h2
  exact Representation.isIrreducible_charTwist _ _

instance instIsIrreducibleSym4Std [CharZero k] : (sym4Std k).IsIrreducible :=
  isIrreducible_sym4Std two_ne_zero

instance instIsIrreducibleSym4TwoDim [CharZero k] : (sym4TwoDim k).IsIrreducible :=
  isIrreducible_sym4TwoDim (by norm_num)

instance instIsIrreducibleSym4SignStd [CharZero k] : (sym4SignStd k).IsIrreducible :=
  isIrreducible_sym4SignStd two_ne_zero

end IrreducibleInstances

section Characters

variable {k : Type*} [Field k]

theorem char_sym4Triv (σ : Perm (Fin 4)) : (sym4Triv k).character σ = 1 := by
  rw [sym4Triv_def, Representation.char_trivial, Module.finrank_self, Nat.cast_one]

theorem char_sym4Sign (σ : Perm (Fin 4)) : (sym4Sign k).character σ = (Perm.sign σ : k) := by
  rw [sym4Sign_def, Representation.char_ofLinearCharacter, coe_signLinearCharacter_apply]

theorem char_sym4SignStd (σ : Perm (Fin 4)) :
    (sym4SignStd k).character σ = (Perm.sign σ : k) * (sym4Std k).character σ := by
  rw [sym4SignStd_def, Representation.char_charTwist, coe_signLinearCharacter_apply, sym4Std_def]

theorem char_sym4Perm (σ : Perm (Fin 4)) :
    (sym4Perm k).character σ = Nat.card {x : Fin 4 // σ • x = x} := char_ofMulAction k (Fin 4) σ

theorem char_sym4FunPerm (σ : Perm (Fin 4)) :
    (sym4FunPerm k).character σ = (sym4Perm k).character σ :=
  (congrFun (Representation.char_iso (sym4PermEquivFunPerm k)) σ).symm

@[simp↓]
theorem char_sym4Triv_rep (j : SymmetricGroupFourClassIndex) :
    (sym4Triv k).character (symmetricGroupFourClassData.rep j) = 1 := char_sym4Triv _

@[simp↓]
theorem char_sym4Std_rep (j : SymmetricGroupFourClassIndex) :
    (sym4Std k).character (symmetricGroupFourClassData.rep j) =
      (![3, 1, -1, 0, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) :=
  char_standardRepresentation_symmetricGroupFourClassData_rep j

@[simp↓]
theorem char_sym4TwoDim_rep (j : SymmetricGroupFourClassIndex) :
    (sym4TwoDim k).character (symmetricGroupFourClassData.rep j) =
      (![2, 0, 2, -1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) :=
  char_symmetricGroupFourTwoDimensionalRepresentation_symmetricGroupFourClassData_rep j

@[simp↓]
theorem char_sym4SignStd_rep (j : SymmetricGroupFourClassIndex) :
    (sym4SignStd k).character (symmetricGroupFourClassData.rep j) =
      (![3, -1, -1, 0, 1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4SignStd, char_sym4Std_rep, coe_sign_rep_eq]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

@[simp↓]
theorem char_sym4Sign_rep (j : SymmetricGroupFourClassIndex) :
    (sym4Sign k).character (symmetricGroupFourClassData.rep j) =
      (![1, -1, 1, 1, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4Sign, coe_sign_rep_eq]

@[simp↓]
theorem char_sym4Perm_rep (j : SymmetricGroupFourClassIndex) :
    (sym4Perm k).character (symmetricGroupFourClassData.rep j) =
      (![4, 2, 0, 1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4Perm, Nat.card_eq_fintype_card]
  have hc : Fintype.card {x : Fin 4 // symmetricGroupFourClassData.rep j • x = x} =
      (![4, 2, 0, 1, 0] : Fin 5 → ℕ) (j.cast numClasses_symmetricGroupFourClassData) := by
    fin_cases j <;> decide
  rw [hc]; fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]

@[simp↓]
theorem char_sym4FunPerm_rep (j : SymmetricGroupFourClassIndex) :
    (sym4FunPerm k).character (symmetricGroupFourClassData.rep j) =
      (![4, 2, 0, 1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4FunPerm, char_sym4Perm_rep]

end Characters

section SignMultIrreducibles

variable {k : Type*} [Field k] [CharZero k]

@[simp]
theorem signMultiplicity_sym4Triv : signMultiplicity (sym4Triv k) = 0 :=
  signMultiplicity_eq_of_rep_vals (sym4Triv k) 1 1 1 1 1 0
    (fun j ↦ by rw [char_sym4Triv_rep]; fin_cases j <;> rfl) (by norm_num)

@[simp]
theorem signMultiplicity_sym4Std : signMultiplicity (sym4Std k) = 0 :=
  signMultiplicity_eq_of_rep_vals (sym4Std k) 3 1 (-1) 0 (-1) 0 char_sym4Std_rep (by norm_num)

@[simp]
theorem signMultiplicity_sym4TwoDim : signMultiplicity (sym4TwoDim k) = 0 :=
  signMultiplicity_eq_of_rep_vals (sym4TwoDim k) 2 0 2 (-1) 0 0 char_sym4TwoDim_rep (by norm_num)

@[simp]
theorem signMultiplicity_sym4SignStd : signMultiplicity (sym4SignStd k) = 0 :=
  signMultiplicity_eq_of_rep_vals (sym4SignStd k) 3 (-1) (-1) 0 1 0
    char_sym4SignStd_rep (by norm_num)

@[simp]
theorem signMultiplicity_sym4Sign : signMultiplicity (sym4Sign k) = 1 :=
  signMultiplicity_eq_of_rep_vals (sym4Sign k) 1 (-1) 1 1 (-1) 1 char_sym4Sign_rep (by norm_num)

@[simp]
theorem signMultiplicity_sym4Perm : signMultiplicity (sym4Perm k) = 0 :=
  signMultiplicity_eq_of_rep_vals (sym4Perm k) 4 2 0 1 0 0 char_sym4Perm_rep (by norm_num)

end SignMultIrreducibles

end Irreducibles

/-! ### 3. Exterior-Power and Symmetric-Square Character Formulas and Self-Duality -/

section ProductCharacters

private noncomputable def directSumWedgeTensorHom (R M N : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) :
    (⨁ i : Fin (n + 1), ⋀[R]^i M ⊗[R] ⋀[R]^(n - i) N) →ₗ[R] ⋀[R]^n (M × N) :=
  DirectSum.toModule R (Fin (n + 1)) (⋀[R]^n (M × N)) fun i ↦
    TauCeti.exteriorPower.wedgeTensor R M N i (n - i) n (by omega)

private noncomputable def directSumWedgeTensorInv (R M N : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) :
    ⋀[R]^n (M × N) →ₗ[R] ⨁ i : Fin (n + 1), ⋀[R]^i M ⊗[R] ⋀[R]^(n - i) N :=
  (∑ i : Fin (n + 1),
      DirectSum.lof R (Fin (n + 1)) (fun j : Fin (n + 1) ↦ ⋀[R]^j M ⊗[R] ⋀[R]^(n - j) N) i ∘ₗ
        TensorProduct.map (TauCeti.exteriorPower.proj R M i)
          (TauCeti.exteriorPower.proj R N (n - i))) ∘ₗ
    ((GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).symm.toLinearMap ∘ₗ
      ((_root_.ExteriorAlgebra.prodEquivTensor R M N).toLinearMap ∘ₗ
        (⋀[R]^n (M × N)).subtype))

private noncomputable def directSumWedgeTensorEquivAux (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) :
    (⨁ i : Fin (n + 1), ⋀[R]^i M ⊗[R] ⋀[R]^(n - i) N) ≃ₗ[R] ⋀[R]^n (M × N) :=
  LinearEquiv.ofLinearMap (directSumWedgeTensorHom R M N n) (directSumWedgeTensorInv R M N n)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      let y := (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).symm
        (_root_.ExteriorAlgebra.prodEquivTensor R M N x)
      have hmap : directSumWedgeTensorHom R M N n (directSumWedgeTensorInv R M N n x) =
          ∑ i : Fin (n + 1), TauCeti.exteriorPower.wedgeTensor R M N i (n - i) n (by omega)
            (TensorProduct.map (TauCeti.exteriorPower.proj R M i)
              (TauCeti.exteriorPower.proj R N (n - i)) y) := by
        simp [directSumWedgeTensorHom, directSumWedgeTensorInv, y]
      rw [hmap, Submodule.coe_sum, TauCeti.exteriorPower.sum_coe_wedgeTensor_map_proj]; simp [y])
    (DirectSum.linearMap_ext R fun k ↦ TensorProduct.ext' fun a b ↦ by
      set z := directSumWedgeTensorHom R M N n (DirectSum.lof R (Fin (n + 1))
        (fun i : Fin (n + 1) ↦ ⋀[R]^i M ⊗[R] ⋀[R]^(n - i) N) k (a ⊗ₜ b))
      have hφ : (z : _root_.ExteriorAlgebra R (M × N)) =
          (_root_.ExteriorAlgebra.prodEquivTensor R M N).symm
            ((a : _root_.ExteriorAlgebra R M) ᵍ⊗ₜ[R] (b : _root_.ExteriorAlgebra R N)) := by
        simp [z, directSumWedgeTensorHom, _root_.ExteriorAlgebra.prodEquivTensor_symm_tmul]
      have hy : (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i M) (fun i ↦ ⋀[R]^i N)).symm
          (_root_.ExteriorAlgebra.prodEquivTensor R M N (z : _root_.ExteriorAlgebra R (M × N))) =
          (a : _root_.ExteriorAlgebra R M) ⊗ₜ[R] (b : _root_.ExteriorAlgebra R N) := by
        rw [hφ, AlgEquiv.apply_symm_apply, GradedTensorProduct.of_symm_of]
      change directSumWedgeTensorInv R M N n z = _
      dsimp only [directSumWedgeTensorInv]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, AlgEquiv.toLinearMap_apply,
        LinearEquiv.coe_toLinearMap, hy, LinearMap.sum_apply, TensorProduct.map_tmul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hzero : TauCeti.exteriorPower.proj R M i (a : _root_.ExteriorAlgebra R M) = 0 := by
          apply Subtype.ext
          rw [TauCeti.exteriorPower.coe_proj_of_mem a.2,
            ite_eq_right (fun h : (k : ℕ) = i ↦ hik (Fin.ext h.symm)), ZeroMemClass.coe_zero]
        rw [hzero, TensorProduct.zero_tmul, map_zero]
      · simp)

private lemma directSumWedgeTensorEquivAux_lof (R M N : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) (i : Fin (n + 1))
    (z : ⋀[R]^i.val M ⊗[R] ⋀[R]^(n - i.val) N) :
    directSumWedgeTensorEquivAux R M N n
        (DirectSum.lof R (Fin (n + 1))
          (fun j : Fin (n + 1) ↦ ⋀[R]^j.val M ⊗[R] ⋀[R]^(n - j.val) N) i z) =
      TauCeti.exteriorPower.wedgeTensor R M N i (n - i) n (by omega) z := by
  simp [directSumWedgeTensorEquivAux, directSumWedgeTensorHom]

/-- Character of the `n`-th exterior power of a direct product of representations. -/
theorem char_exteriorPower_prod {k G V W : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (n : ℕ) (g : G) :
    ((ρ.prod σ).exteriorPower n).character g =
      ∑ i : Fin (n + 1), (ρ.exteriorPower i).character g *
        (σ.exteriorPower (n - i)).character g := by
  let e1 := directSumWedgeTensorEquivAux k V W n
  let e2 := DirectSum.linearEquivFunOnFintype k (Fin (n + 1))
    (fun i : Fin (n + 1) ↦ ⋀[k]^i.val V ⊗[k] ⋀[k]^(n - i.val) W)
  let e := e1.symm.trans e2
  have hconj : e.conj (((ρ.prod σ).exteriorPower n) g) =
      LinearMap.piMap fun i : Fin (n + 1) ↦
        TensorProduct.map ((ρ.exteriorPower i) g) ((σ.exteriorPower (n - i)) g) := by
    apply LinearMap.ext; intro y; obtain ⟨w, rfl⟩ := e2.surjective y
    have hact : (((ρ.prod σ).exteriorPower n) g) (directSumWedgeTensorEquivAux k V W n w) =
        directSumWedgeTensorEquivAux k V W n (DirectSum.lmap (fun j : Fin (n + 1) ↦
          TensorProduct.map ((ρ.exteriorPower j.val) g) ((σ.exteriorPower (n - j.val)) g)) w) := by
      suffices heq :
          (((ρ.prod σ).exteriorPower n) g).comp
              (directSumWedgeTensorEquivAux k V W n).toLinearMap =
            (directSumWedgeTensorEquivAux k V W n).toLinearMap.comp
              (DirectSum.lmap fun j : Fin (n + 1) ↦
                TensorProduct.map ((ρ.exteriorPower j.val) g)
                  ((σ.exteriorPower (n - j.val)) g)) from
        LinearMap.congr_fun heq w
      refine DirectSum.linearMap_ext k fun i ↦ TensorProduct.ext' fun a b ↦ Subtype.ext <| ?_
      have hinl : (ρ.prod σ) g ∘ₗ LinearMap.inl k V W = LinearMap.inl k V W ∘ₗ ρ g := by
        ext <;> simp
      have hinr : (ρ.prod σ) g ∘ₗ LinearMap.inr k V W = LinearMap.inr k V W ∘ₗ σ g := by
        ext <;> simp
      have h1 := AlgHom.congr_fun (_root_.ExteriorAlgebra.map_comp_map
        (LinearMap.inl k V W) ((ρ.prod σ) g)) a
      have h2 := AlgHom.congr_fun (_root_.ExteriorAlgebra.map_comp_map
        (LinearMap.inr k V W) ((ρ.prod σ) g)) b
      have h3 := AlgHom.congr_fun (_root_.ExteriorAlgebra.map_comp_map
        (ρ g) (LinearMap.inl k V W)) a
      have h4 := AlgHom.congr_fun (_root_.ExteriorAlgebra.map_comp_map
        (σ g) (LinearMap.inr k V W)) b
      simp only [AlgHom.comp_apply] at h1 h2 h3 h4
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [DirectSum.lmap_lof, TensorProduct.map_tmul, directSumWedgeTensorEquivAux_lof,
        directSumWedgeTensorEquivAux_lof]
      simp only [Representation.exteriorPower_apply, _root_.exteriorPower.coe_map,
        TauCeti.exteriorPower.coe_wedgeTensor_tmul, map_mul]
      rw [h1, h2, hinl, hinr, ← h3, ← h4]
    have hesymm : e.symm (e2 w) = directSumWedgeTensorEquivAux k V W n w := by
      dsimp only [e, e1]
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_symm]
    rw [LinearEquiv.conj_apply_apply, hesymm, hact]
    ext i; dsimp only [e]
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      DirectSum.linearEquivFunOnFintype_apply, DirectSum.lmap_apply, LinearMap.coe_piMap]
    rfl
  rw [Representation.character, ← LinearMap.trace_conj' _ e, hconj, LinearMap.trace_piMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Representation.character] using
    LinearMap.trace_tensorProduct' ((ρ.exteriorPower i) g) ((σ.exteriorPower (n - i)) g)

/-- Character of the `n`-th exterior power of a trivial finite-dimensional representation. -/
theorem char_trivial_exteriorPower {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) (g : G) :
    ((Representation.trivial k G V).exteriorPower n).character g =
      ((Module.finrank k V).choose n : k) := by
  have htriv : (Representation.trivial k G V).exteriorPower n =
      Representation.trivial k G (⋀[k]^n V) := by
    ext; simp [Representation.exteriorPower_apply]
  rw [htriv, Representation.char_trivial, _root_.exteriorPower.finrank_eq]

/-- Character of the symmetric square of a direct product of representations away from char `2`. -/
theorem char_symmetricSquare_prod {k : Type} {G V W : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (h2 : (2 : k) ≠ 0) (ρ : Representation k G V) (σ : Representation k G W) (g : G) :
    ((ρ.prod σ).symmetricPower 2).character g =
      (ρ.symmetricPower 2).character g + ρ.character g * σ.character g +
        (σ.symmetricPower 2).character g := by
  rw [Representation.char_symmetricSquare _ _ h2, Representation.char_symmetricSquare ρ _ h2,
    Representation.char_symmetricSquare σ _ h2, Representation.char_prod, Representation.char_prod]
  field_simp [h2]; ring

/-- Every permutation in `S₄` is conjugate to its inverse. -/
theorem isConj_inv_perm_fin_four (σ : Perm (Fin 4)) : IsConj σ σ⁻¹ := by
  have hrep : ∀ j : SymmetricGroupFourClassIndex,
      IsConj (symmetricGroupFourClassData.rep j) (symmetricGroupFourClassData.rep j)⁻¹ := by
    intro j; fin_cases j <;> decide
  exact (symmetricGroupFourClassData.isConj_rep_index σ).symm.trans
    ((hrep (symmetricGroupFourClassData.index σ)).trans
      (isConj_inv_iff.mp (symmetricGroupFourClassData.isConj_rep_index σ)))

/-- Every representation of `S₄` has the same character as its dual. -/
theorem char_dual_sym4 {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k (Perm (Fin 4)) V) :
    ρ.dual.character = ρ.character := by
  funext σ; rw [Representation.char_dual]
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_inv_perm_fin_four σ)
  rw [← hτ, Representation.char_conj]

/-- Over a field of characteristic zero, every finite-dimensional representation of `S₄` is
equivalent to its dual. -/
theorem nonempty_equiv_dual_sym4 {k : Type} {V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin 4)) V) : Nonempty (ρ.dual.Equiv ρ) :=
  Representation.nonempty_equiv_of_character_eq ρ.dual ρ (char_dual_sym4 ρ)

/-- In characteristic zero, the dual of an `S₄`-representation has the same sign multiplicity. -/
theorem signMultiplicity_dual_sym4 {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (Perm (Fin 4)) V) :
    signMultiplicity ρ.dual = signMultiplicity ρ :=
  signMultiplicity_eq_of_character_eq (char_dual_sym4 ρ)

end ProductCharacters

/-! ### 4. Exterior, Tensor, and Symmetric-Power Identities on `S₄` -/

section Sym4Identities

private lemma rep_sq_card_values (j : SymmetricGroupFourClassIndex) :
    Fintype.card {x : Fin 4 //
        (symmetricGroupFourClassData.rep j * symmetricGroupFourClassData.rep j) • x = x} =
      (![4, 4, 4, 1, 0] : Fin 5 → ℕ) (j.cast numClasses_symmetricGroupFourClassData) := by
  fin_cases j <;> decide

private lemma rep_sq_sym4_values (k : Type*) [Field k] (j : SymmetricGroupFourClassIndex) :
    (sym4Std k).character (symmetricGroupFourClassData.rep j *
        symmetricGroupFourClassData.rep j) =
      (![3, 3, 3, 0, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [sym4Std_def, char_standardRepresentation, char_ofMulAction, Nat.card_eq_fintype_card,
    rep_sq_card_values]
  fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]

private lemma rep_sq_sym4SignStd_values (k : Type*) [Field k] (j : SymmetricGroupFourClassIndex) :
    (sym4SignStd k).character (symmetricGroupFourClassData.rep j *
        symmetricGroupFourClassData.rep j) =
      (![3, 3, 3, 0, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4SignStd, map_mul, Units.val_mul, ← sq, Int.cast_pow]
  have hsq : ((Perm.sign (symmetricGroupFourClassData.rep j) : ℤ) : k) ^ 2 = 1 := by
    rw [coe_sign_rep_eq]; generalize j.cast numClasses_symmetricGroupFourClassData = j'
    fin_cases j' <;> norm_num
  rw [hsq, one_mul, rep_sq_sym4_values]

private lemma perm_rep_sq_values (k : Type*) [Field k] (j : SymmetricGroupFourClassIndex) :
    (sym4Perm k).character (symmetricGroupFourClassData.rep j *
        symmetricGroupFourClassData.rep j) =
      (![4, 4, 4, 1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4Perm, Nat.card_eq_fintype_card, rep_sq_card_values]
  fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]

/-- The zeroth exterior power of `sym4Std` is equivalent to `sym4Triv`. -/
noncomputable def sym4StdExteriorPowerZeroEquiv (k : Type*) [CommRing k] :
    ((sym4Std k).exteriorPower 0).Equiv (sym4Triv k) :=
  Representation.exteriorPowerZeroEquiv (sym4Std k)

/-- The first exterior power of `sym4Std` is equivalent to `sym4Std`. -/
noncomputable def sym4StdExteriorPowerOneEquiv (k : Type*) [CommRing k] :
    ((sym4Std k).exteriorPower 1).Equiv (sym4Std k) :=
  Representation.exteriorPowerOneEquiv (sym4Std k)

/-- Character of `⋀²(sym4Std)` equals the character of `sym4SignStd` when `2 ≠ 0`. -/
theorem char_sym4Std_exteriorPower_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ((sym4Std k).exteriorPower 2).character = (sym4SignStd k).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_exteriorSquare _ _ h2, char_sym4Std_rep, rep_sq_sym4_values,
    char_sym4SignStd_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero, `⋀²(sym4Std) ≃ sym4SignStd`. -/
theorem nonempty_equiv_sym4Std_exteriorPower_two {k : Type} [Field k] [CharZero k] :
    Nonempty (((sym4Std k).exteriorPower 2).Equiv (sym4SignStd k)) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_sym4Std_exteriorPower_two two_ne_zero)

private lemma det_sym4Perm {k : Type*} [Field k] (σ : Perm (Fin 4)) :
    LinearMap.det (sym4Perm k σ) = (Perm.sign σ : k) := by
  rw [sym4Perm_def, ← LinearMap.det_toMatrix (MonoidAlgebra.basis (Fin 4) k)]
  have hmat : LinearMap.toMatrix (MonoidAlgebra.basis (Fin 4) k)
      (MonoidAlgebra.basis (Fin 4) k)
      (Representation.ofMulAction k (Perm (Fin 4)) (Fin 4) σ) = σ⁻¹.permMatrix k := by
    ext i j
    simp only [LinearMap.toMatrix_apply, MonoidAlgebra.basis_repr, MonoidAlgebra.basis_apply,
      Representation.ofMulAction_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, Equiv.Perm.smul_def, eq_comm, Equiv.Perm.inv_def]
    by_cases h : i = σ j
    · subst h; simp
    · have hne : j ≠ σ.symm i := fun hj ↦ h (by rw [hj, Equiv.apply_symm_apply])
      simp [h, hne]
  rw [hmat, Matrix.det_permutation, Equiv.Perm.sign_inv]

/-- Determinant of `sym4Std k σ` equals `Perm.sign σ` over every field `k`. -/
theorem det_sym4Std {k : Type*} [Field k] (σ : Perm (Fin 4)) :
    LinearMap.det (sym4Std k σ) = (Perm.sign σ : k) := by
  have h0 := congrArg (Polynomial.eval 0) (charpoly_augmentationSubrepresentation_mul_X_sub_one
    (k := k) (G := Perm (Fin 4)) (X := Fin 4) σ)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    zero_sub, mul_neg, mul_one, ← Polynomial.coeff_zero_eq_eval_zero,
    toRepresentation_augmentationSubrepresentation] at h0
  have hdimStd : finrank k (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule =
      3 := by rw [finrank_augmentationSubrepresentation, Fintype.card_fin]
  have hdetStd : LinearMap.det (sym4Std k σ) =
      (-1 : k) ^ 3 * (standardRepresentation k (Fin 4) σ).charpoly.coeff 0 := by
    rw [sym4Std_def, ← LinearMap.det_toMatrix (Module.finBasis k _),
      Matrix.det_eq_sign_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin, hdimStd]
  have hdetPerm : LinearMap.det (sym4Perm k σ) =
      (-1 : k) ^ 4 * (Representation.ofMulAction k (Perm (Fin 4)) (Fin 4) σ).charpoly.coeff 0 := by
    rw [sym4Perm_def, ← LinearMap.det_toMatrix (MonoidAlgebra.basis (Fin 4) k),
      Matrix.det_eq_sign_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
  norm_num at hdetStd hdetPerm; rw [hdetStd, h0, ← hdetPerm, det_sym4Perm]

/-- Over every field, `⋀³(sym4Std)` is equivariantly isomorphic to `sym4Sign`. -/
noncomputable def sym4StdExteriorPowerThreeEquiv (k : Type*) [Field k] :
    ((sym4Std k).exteriorPower 3).Equiv (sym4Sign k) := by
  have hdim : finrank k (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule =
      3 := by rw [finrank_augmentationSubrepresentation, Fintype.card_fin]
  let b := (Module.finBasis k _).reindex (finCongr hdim)
  refine Representation.Equiv.mk b.exteriorPowerTopEquiv fun σ ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.exteriorPower_apply,
    b.map_exteriorPower_top_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    sym4Sign_def, Representation.ofLinearCharacter_apply, coe_signLinearCharacter_apply]
  rw [det_sym4Std]; rfl

/-- Character of `⋀³(sym4Std)` equals the character of `sym4Sign` over every field. -/
theorem char_sym4Std_exteriorPower_three {k : Type*} [Field k] :
    ((sym4Std k).exteriorPower 3).character = (sym4Sign k).character :=
  Representation.char_iso (sym4StdExteriorPowerThreeEquiv k)

/-- Above degree `3`, every exterior power of `sym4Std` is subsingleton. -/
theorem subsingleton_sym4Std_exteriorPower_of_four_le {k : Type*} [Field k] {d : ℕ}
    (hd : 4 ≤ d) :
    Subsingleton (⋀[k]^d (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule) := by
  have hdim : finrank k (augmentationSubrepresentation k (Perm (Fin 4)) (Fin 4)).toSubmodule < d :=
    by rw [finrank_augmentationSubrepresentation, Fintype.card_fin]; omega
  exact ⟨fun x y ↦ by
    rw [exteriorPower.eq_zero_of_finrank_lt d hdim x, exteriorPower.eq_zero_of_finrank_lt d hdim y]⟩

/-- Above degree `3`, the character of `⋀^d(sym4Std)` vanishes. -/
theorem char_sym4Std_exteriorPower_of_four_le {k : Type*} [Field k] {d : ℕ} (hd : 4 ≤ d) :
    ((sym4Std k).exteriorPower d).character = 0 := by
  have := subsingleton_sym4Std_exteriorPower_of_four_le (k := k) hd
  funext σ
  rw [Representation.character, Subsingleton.elim (((sym4Std k).exteriorPower d) σ) 0, map_zero,
    Pi.zero_apply]

private lemma char_tprod_eq_of_rep_conj {k V₁ V₂ W : Type*} [Field k] [AddCommGroup V₁]
    [Module k V₁] [FiniteDimensional k V₁] [AddCommGroup V₂] [Module k V₂]
    [FiniteDimensional k V₂] [AddCommGroup W] [Module k W]
    (ρ₁ : Representation k (Perm (Fin 4)) V₁) (ρ₂ : Representation k (Perm (Fin 4)) V₂)
    (τ : Representation k (Perm (Fin 4)) W)
    (h : ∀ j : SymmetricGroupFourClassIndex,
      ρ₁.character (symmetricGroupFourClassData.rep j) *
          ρ₂.character (symmetricGroupFourClassData.rep j) =
        τ.character (symmetricGroupFourClassData.rep j)) :
    (Representation.tprod ρ₁ ρ₂).character = τ.character := by
  rw [Representation.char_tensor]; refine funext fun σ ↦ ?_
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (symmetricGroupFourClassData.isConj_rep_index σ)
  rw [Pi.mul_apply, ← hγ, Representation.char_conj, Representation.char_conj,
    Representation.char_conj, h]

/-- Character decomposition of `sym4Std ⊗ sym4Std`. -/
theorem char_sym4Std_tprod_sym4Std {k : Type*} [Field k] :
    (Representation.tprod (sym4Std k) (sym4Std k)).character =
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4TwoDim k).prod (sym4SignStd k)))).character :=
  char_tprod_eq_of_rep_conj _ _ _ fun j ↦ by
    simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep,
      char_sym4SignStd_rep]
    generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

/-- In characteristic zero, `sym4Std ⊗ sym4Std ≃ sym4Triv ⊕ sym4Std ⊕ sym4TwoDim ⊕ sym4SignStd`. -/
theorem nonempty_equiv_sym4Std_tprod_sym4Std {k : Type*} [Field k] [CharZero k] :
    Nonempty ((Representation.tprod (sym4Std k) (sym4Std k)).Equiv
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4TwoDim k).prod (sym4SignStd k))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ char_sym4Std_tprod_sym4Std

/-- Character decomposition of `sym4SignStd ⊗ sym4SignStd`. -/
theorem char_sym4SignStd_tprod_sym4SignStd {k : Type*} [Field k] :
    (Representation.tprod (sym4SignStd k) (sym4SignStd k)).character =
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4TwoDim k).prod (sym4SignStd k)))).character :=
  char_tprod_eq_of_rep_conj _ _ _ fun j ↦ by
    simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep,
      char_sym4SignStd_rep]
    generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

/-- In characteristic zero, `sym4SignStd ⊗ sym4SignStd` has the same decomposition as
`sym4Std ⊗ sym4Std`. -/
theorem nonempty_equiv_sym4SignStd_tprod_sym4SignStd {k : Type*} [Field k] [CharZero k] :
    Nonempty ((Representation.tprod (sym4SignStd k) (sym4SignStd k)).Equiv
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4TwoDim k).prod (sym4SignStd k))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ char_sym4SignStd_tprod_sym4SignStd

/-- Character decomposition of `sym4Std ⊗ sym4SignStd`. -/
theorem char_sym4Std_tprod_sym4SignStd {k : Type*} [Field k] :
    (Representation.tprod (sym4Std k) (sym4SignStd k)).character =
      ((sym4Sign k).prod ((sym4SignStd k).prod ((sym4TwoDim k).prod (sym4Std k)))).character :=
  char_tprod_eq_of_rep_conj _ _ _ fun j ↦ by
    simp only [Representation.char_prod, char_sym4Sign_rep, char_sym4SignStd_rep,
      char_sym4TwoDim_rep, char_sym4Std_rep]
    generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

/-- In characteristic zero,
`sym4Std ⊗ sym4SignStd ≃ sym4Sign ⊕ sym4SignStd ⊕ sym4TwoDim ⊕ sym4Std`. -/
theorem nonempty_equiv_sym4Std_tprod_sym4SignStd {k : Type*} [Field k] [CharZero k] :
    Nonempty ((Representation.tprod (sym4Std k) (sym4SignStd k)).Equiv
      ((sym4Sign k).prod ((sym4SignStd k).prod ((sym4TwoDim k).prod (sym4Std k))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ char_sym4Std_tprod_sym4SignStd

/-- Character decomposition of `Sym²(sym4Std)` when `2 ≠ 0`. -/
theorem char_sym4Std_symmetricPower_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ((sym4Std k).symmetricPower 2).character =
      ((sym4Triv k).prod ((sym4Std k).prod (sym4TwoDim k))).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_symmetricSquare _ _ h2, char_sym4Std_rep, rep_sq_sym4_values]
  simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero, `Sym²(sym4Std) ≃ sym4Triv ⊕ sym4Std ⊕ sym4TwoDim`. -/
theorem nonempty_equiv_sym4Std_symmetricPower_two {k : Type} [Field k] [CharZero k] :
    Nonempty (((sym4Std k).symmetricPower 2).Equiv
      ((sym4Triv k).prod ((sym4Std k).prod (sym4TwoDim k)))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_sym4Std_symmetricPower_two two_ne_zero)

/-- `Sym²(sym4Std)` has sign multiplicity `0`. -/
theorem signMultiplicity_sym4Std_symmetricPower_two {k : Type} [Field k] [CharZero k] :
    signMultiplicity ((sym4Std k).symmetricPower 2) = 0 := by
  rw [signMultiplicity_eq_of_character_eq (char_sym4Std_symmetricPower_two two_ne_zero)]; simp

/-- Character decomposition of `Sym²(sym4SignStd)` when `2 ≠ 0`: it coincides with
`Sym²(sym4Std)` and contains `sym4Std`, not `sym4SignStd`. -/
theorem char_sym4SignStd_symmetricPower_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ((sym4SignStd k).symmetricPower 2).character =
      ((sym4Triv k).prod ((sym4Std k).prod (sym4TwoDim k))).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_symmetricSquare _ _ h2, char_sym4SignStd_rep, rep_sq_sym4SignStd_values]
  simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero, `Sym²(sym4SignStd) ≃ sym4Triv ⊕ sym4Std ⊕ sym4TwoDim`. -/
theorem nonempty_equiv_sym4SignStd_symmetricPower_two {k : Type} [Field k] [CharZero k] :
    Nonempty (((sym4SignStd k).symmetricPower 2).Equiv
      ((sym4Triv k).prod ((sym4Std k).prod (sym4TwoDim k)))) :=
  Representation.nonempty_equiv_of_character_eq _ _
    (char_sym4SignStd_symmetricPower_two two_ne_zero)

/-- `Sym²(sym4SignStd)` has sign multiplicity `0`. -/
theorem signMultiplicity_sym4SignStd_symmetricPower_two {k : Type} [Field k] [CharZero k] :
    signMultiplicity ((sym4SignStd k).symmetricPower 2) = 0 := by
  rw [signMultiplicity_eq_of_character_eq (char_sym4SignStd_symmetricPower_two two_ne_zero)]; simp

/-- Separation theorem: `Sym²(sym4SignStd)` is not equivalent to
`sym4Triv ⊕ sym4SignStd ⊕ sym4TwoDim` whenever `2 ≠ 0`, as detected by the character at `(0 1)`. -/
theorem not_nonempty_equiv_sym4SignStd_symmetricPower_two_signStd {k : Type} [Field k]
    (h2 : (2 : k) ≠ 0) :
    ¬ Nonempty (((sym4SignStd k).symmetricPower 2).Equiv
      ((sym4Triv k).prod ((sym4SignStd k).prod (sym4TwoDim k)))) := by
  rintro ⟨e⟩
  have hchar := congrFun (Representation.char_iso e)
    (symmetricGroupFourClassData.rep ⟨1, by rw [numClasses_symmetricGroupFourClassData]; decide⟩)
  rw [char_sym4SignStd_symmetricPower_two h2] at hchar
  simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep,
    char_sym4SignStd_rep] at hchar
  norm_num [Fin.cast, Matrix.cons_val] at hchar; exact h2 hchar

/-- Character of `⋀²(sym4SignStd)` equals the character of `sym4SignStd` when `2 ≠ 0`. -/
theorem char_sym4SignStd_exteriorPower_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ((sym4SignStd k).exteriorPower 2).character = (sym4SignStd k).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_exteriorSquare _ _ h2, char_sym4SignStd_rep, rep_sq_sym4SignStd_values]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero, `⋀²(sym4SignStd) ≃ sym4SignStd`. -/
theorem nonempty_equiv_sym4SignStd_exteriorPower_two {k : Type} [Field k] [CharZero k] :
    Nonempty (((sym4SignStd k).exteriorPower 2).Equiv (sym4SignStd k)) :=
  Representation.nonempty_equiv_of_character_eq _ _
    (char_sym4SignStd_exteriorPower_two two_ne_zero)

/-- When `2 ≠ 0`, `sym4Perm k ≃ sym4Triv k × sym4Std k`. -/
noncomputable def sym4PermEquivTrivProdStd {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (sym4Perm k).Equiv ((sym4Triv k).prod (sym4Std k)) := by
  have h4 : IsUnit (Fintype.card (Fin 4) : k) := by
    rw [Fintype.card_fin]
    have h4ne : (4 : k) ≠ 0 := by
      have h4eq : (4 : k) = 2 * 2 := by norm_num
      rw [h4eq]; exact mul_ne_zero h2 h2
    exact IsUnit.mk0 _ h4ne
  let e := ofMulActionEquivProdAugmentation k (Perm (Fin 4)) (Fin 4) h4
  refine Representation.Equiv.mk e.toLinearEquiv fun σ ↦ LinearMap.ext fun v ↦ ?_
  have h := LinearMap.congr_fun (e.isIntertwining' σ) v
  rw [sym4Perm_def, sym4Triv_def, sym4Std_def, ← toRepresentation_augmentationSubrepresentation]
  exact h

/-- Character decomposition of `⋀²(k[Fin 4])` when `2 ≠ 0`. -/
theorem char_sym4Perm_exteriorPower_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ((sym4Perm k).exteriorPower 2).character = ((sym4Std k).prod (sym4SignStd k)).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_exteriorSquare _ _ h2, char_sym4Perm_rep, perm_rep_sq_values]
  simp only [Representation.char_prod, char_sym4Std_rep, char_sym4SignStd_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero, `⋀²(k[Fin 4]) ≃ sym4Std ⊕ sym4SignStd`. -/
theorem nonempty_equiv_sym4Perm_exteriorPower_two {k : Type} [Field k] [CharZero k] :
    Nonempty (((sym4Perm k).exteriorPower 2).Equiv ((sym4Std k).prod (sym4SignStd k))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_sym4Perm_exteriorPower_two two_ne_zero)

/-- `⋀²(k[Fin 4])` has sign multiplicity `0`. -/
theorem signMultiplicity_sym4Perm_exteriorPower_two {k : Type} [Field k] [CharZero k] :
    signMultiplicity ((sym4Perm k).exteriorPower 2) = 0 := by
  rw [signMultiplicity_eq_of_character_eq (char_sym4Perm_exteriorPower_two two_ne_zero)]; simp

private lemma char_extTwo_sym4Perm_sq_rep {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (j : SymmetricGroupFourClassIndex) :
    ((sym4Perm k).exteriorPower 2).character
        (symmetricGroupFourClassData.rep j * symmetricGroupFourClassData.rep j) =
      (![6, 6, 6, 0, -2] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_sym4Perm_exteriorPower_two h2, Representation.char_prod,
    rep_sq_sym4_values, rep_sq_sym4SignStd_values]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

/-- Character decomposition of `Sym²(⋀²(k[Fin 4]))` when `2 ≠ 0`. -/
theorem char_symTwo_extTwo_sym4Perm {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    (((sym4Perm k).exteriorPower 2).symmetricPower 2).character =
      (((sym4Triv k).prod (sym4Triv k)).prod
        (((sym4Std k).prod ((sym4Std k).prod (sym4Std k))).prod
          (((sym4TwoDim k).prod ((sym4TwoDim k).prod (sym4TwoDim k))).prod
            ((sym4SignStd k).prod (sym4Sign k))))).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_symmetricSquare _ _ h2, char_extTwo_sym4Perm_sq_rep h2,
    char_sym4Perm_exteriorPower_two h2]
  simp only [Representation.char_prod, char_sym4Triv_rep, char_sym4Std_rep, char_sym4TwoDim_rep,
    char_sym4SignStd_rep, char_sym4Sign_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero,
`Sym²(⋀²(k[Fin 4])) ≃ 2 sym4Triv ⊕ 3 sym4Std ⊕ 3 sym4TwoDim ⊕ sym4SignStd ⊕ sym4Sign`. -/
theorem nonempty_equiv_symTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    Nonempty ((((sym4Perm k).exteriorPower 2).symmetricPower 2).Equiv
      (((sym4Triv k).prod (sym4Triv k)).prod
        (((sym4Std k).prod ((sym4Std k).prod (sym4Std k))).prod
          (((sym4TwoDim k).prod ((sym4TwoDim k).prod (sym4TwoDim k))).prod
            ((sym4SignStd k).prod (sym4Sign k)))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_symTwo_extTwo_sym4Perm two_ne_zero)

/-- `Sym²(⋀²(k[Fin 4]))` has sign multiplicity `1`. -/
theorem signMultiplicity_symTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    signMultiplicity (((sym4Perm k).exteriorPower 2).symmetricPower 2) = 1 := by
  rw [signMultiplicity_eq_of_character_eq (char_symTwo_extTwo_sym4Perm two_ne_zero)]; simp

/-- Character decomposition of `⋀²(⋀²(k[Fin 4]))` when `2 ≠ 0`. -/
theorem char_extTwo_extTwo_sym4Perm {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    (((sym4Perm k).exteriorPower 2).exteriorPower 2).character =
      ((sym4Sign k).prod ((sym4Std k).prod ((sym4TwoDim k).prod
        ((sym4SignStd k).prod ((sym4SignStd k).prod (sym4SignStd k)))))).character := by
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  rw [Representation.char_exteriorSquare _ _ h2, char_extTwo_sym4Perm_sq_rep h2,
    char_sym4Perm_exteriorPower_two h2]
  simp only [Representation.char_prod, char_sym4Sign_rep, char_sym4Std_rep, char_sym4TwoDim_rep,
    char_sym4SignStd_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'
  fin_cases j' <;> field_simp [h2] <;> norm_num

/-- In characteristic zero,
`⋀²(⋀²(k[Fin 4])) ≃ sym4Sign ⊕ sym4Std ⊕ sym4TwoDim ⊕ 3 sym4SignStd`. -/
theorem nonempty_equiv_extTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    Nonempty ((((sym4Perm k).exteriorPower 2).exteriorPower 2).Equiv
      ((sym4Sign k).prod ((sym4Std k).prod ((sym4TwoDim k).prod
        ((sym4SignStd k).prod ((sym4SignStd k).prod (sym4SignStd k))))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_extTwo_extTwo_sym4Perm two_ne_zero)

/-- `⋀²(⋀²(k[Fin 4]))` has sign multiplicity `1`. -/
theorem signMultiplicity_extTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    signMultiplicity (((sym4Perm k).exteriorPower 2).exteriorPower 2) = 1 := by
  rw [signMultiplicity_eq_of_character_eq (char_extTwo_extTwo_sym4Perm two_ne_zero)]; simp

/-- When `2 ≠ 0`, `End_k(k[Fin 4])` splits equivariantly as `sym4Triv ⊕ sym4Sl`. -/
noncomputable def linHomSym4PermEquivTrivProdSl {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (Representation.linHom (sym4Perm k) (sym4Perm k)).Equiv ((sym4Triv k).prod (sym4Sl k)) := by
  have h4 : (4 : k) ≠ 0 := by
    have h4eq : (4 : k) = 2 * 2 := by norm_num
    rw [h4eq]; exact mul_ne_zero h2 h2
  have htraceId : LinearMap.trace k (MonoidAlgebra k (Fin 4)) LinearMap.id = 4 := by
    have hdim : finrank k (MonoidAlgebra k (Fin 4)) = 4 := by
      rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Fin 4) k), Fintype.card_fin]
    rw [LinearMap.trace_id, hdim]; norm_num
  have hcomp (g : Perm (Fin 4)) : (sym4Perm k g).comp (sym4Perm k g⁻¹) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hcomp' (g : Perm (Fin 4)) : (sym4Perm k g⁻¹).comp (sym4Perm k g) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  have htr (g : Perm (Fin 4)) (f : MonoidAlgebra k (Fin 4) →ₗ[k] MonoidAlgebra k (Fin 4)) :
      LinearMap.trace k (MonoidAlgebra k (Fin 4)) ((sym4Perm k g) ∘ₗ f ∘ₗ (sym4Perm k g⁻¹)) =
        LinearMap.trace k (MonoidAlgebra k (Fin 4)) f := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hcomp', LinearMap.comp_id]
  let tr : Module.End k (MonoidAlgebra k (Fin 4)) →ₗ[k] k :=
    (4 : k)⁻¹ • LinearMap.trace k (MonoidAlgebra k (Fin 4))
  have htr_conj (g : Perm (Fin 4)) (f : Module.End k (MonoidAlgebra k (Fin 4))) :
      tr ((sym4Perm k g) ∘ₗ f ∘ₗ (sym4Perm k g⁻¹)) = tr f := by
    simp only [tr, LinearMap.smul_apply, htr]
  let proj : Module.End k (MonoidAlgebra k (Fin 4)) →ₗ[k] Module.End k (MonoidAlgebra k (Fin 4)) :=
    LinearMap.id - tr.smulRight LinearMap.id
  have hmem (f : Module.End k (MonoidAlgebra k (Fin 4))) :
      proj f ∈ (sym4SlSubrep k).toSubmodule := by
    change LinearMap.trace k (MonoidAlgebra k (Fin 4)) (f - tr f • LinearMap.id) = 0
    rw [map_sub, map_smul, htraceId, smul_eq_mul]
    change LinearMap.trace k (MonoidAlgebra k (Fin 4)) f -
      ((4 : k)⁻¹ * LinearMap.trace k (MonoidAlgebra k (Fin 4)) f) * 4 = 0
    rw [mul_right_comm, inv_mul_cancel₀ h4, one_mul, sub_self]
  let fwd : Module.End k (MonoidAlgebra k (Fin 4)) →ₗ[k] k × (sym4SlSubrep k).toSubmodule :=
    tr.prod (proj.codRestrict (sym4SlSubrep k).toSubmodule hmem)
  let bwd : (k × (sym4SlSubrep k).toSubmodule) →ₗ[k] Module.End k (MonoidAlgebra k (Fin 4)) :=
    (LinearMap.id (R := k)).smulRight LinearMap.id ∘ₗ LinearMap.fst k k _ +
      (sym4SlSubrep k).toSubmodule.subtype ∘ₗ LinearMap.snd k k _
  have htr_bwd (c : k) (f : (sym4SlSubrep k).toSubmodule) : tr (bwd (c, f)) = c := by
    have htf : LinearMap.trace k (MonoidAlgebra k (Fin 4)) f.1 = 0 := f.2
    have hb : bwd (c, f) = c • LinearMap.id + f.1 := rfl
    change (4 : k)⁻¹ * LinearMap.trace k (MonoidAlgebra k (Fin 4)) (bwd (c, f)) = c
    rw [hb, map_add, map_smul, htraceId, htf, add_zero, smul_eq_mul, mul_left_comm,
      inv_mul_cancel₀ h4, mul_one]
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun ⟨c, f⟩ ↦ Prod.ext (htr_bwd c f) (Subtype.ext <| by
        change bwd (c, f) - tr (bwd (c, f)) • LinearMap.id = f.1
        rw [htr_bwd]; change c • LinearMap.id + f.1 - c • LinearMap.id = f.1; abel))
      (LinearMap.ext fun f ↦ by change tr f • LinearMap.id + (f - tr f • LinearMap.id) = f; abel))
    fun g ↦ LinearMap.ext fun f ↦ Prod.ext (htr_conj g f) (Subtype.ext <| by
      change (sym4Perm k g) ∘ₗ f ∘ₗ (sym4Perm k g⁻¹) -
          tr ((sym4Perm k g) ∘ₗ f ∘ₗ (sym4Perm k g⁻¹)) • LinearMap.id =
        (sym4Perm k g) ∘ₗ (f - tr f • LinearMap.id) ∘ₗ (sym4Perm k g⁻¹)
      rw [htr_conj, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, hcomp])

/-- When `2 ≠ 0`, `k[Fin 4] ⊗ k[Fin 4]^*` splits equivariantly as `sym4Triv ⊕ sym4Sl`. -/
noncomputable def sym4PermTprodDualEquivTrivProdSl {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (Representation.tprod (sym4Perm k) (sym4Perm k).dual).Equiv ((sym4Triv k).prod (sym4Sl k)) :=
  ((Representation.TensorProduct.comm (sym4Perm k) (sym4Perm k).dual).trans
    (Representation.Equiv.dualTensorHom (sym4Perm k) (sym4Perm k))).trans
    (linHomSym4PermEquivTrivProdSl h2)

/-- Character decomposition of `sl₄` when `2 ≠ 0`. -/
theorem char_sym4Sl {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (sym4Sl k).character =
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4Std k).prod ((sym4Std k).prod
        ((sym4TwoDim k).prod (sym4SignStd k)))))).character := by
  have hsplit := congrFun (Representation.char_iso (linHomSym4PermEquivTrivProdSl h2))
  refine symmetricGroupFourClassData.character_eq_of_rep fun j ↦ ?_
  have hj := hsplit (symmetricGroupFourClassData.rep j)
  rw [Representation.char_linHom, Representation.char_prod, char_sym4Triv_rep] at hj
  have hinv : (sym4Perm k).character (symmetricGroupFourClassData.rep j)⁻¹ =
      (sym4Perm k).character (symmetricGroupFourClassData.rep j) := by
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (isConj_inv_perm_fin_four (symmetricGroupFourClassData.rep j))
    rw [← hτ, Representation.char_conj]
  rw [hinv, char_sym4Perm_rep] at hj
  have hsl : (sym4Sl k).character (symmetricGroupFourClassData.rep j) =
      (![4, 2, 0, 1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) *
        (![4, 2, 0, 1, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) - 1 :=
    eq_sub_of_add_eq' hj.symm
  simp only [Representation.char_prod, hsl, char_sym4Triv_rep, char_sym4Std_rep,
    char_sym4TwoDim_rep, char_sym4SignStd_rep]
  generalize j.cast numClasses_symmetricGroupFourClassData = j'; fin_cases j' <;> norm_num

/-- In characteristic zero, `sl₄ ≃ sym4Triv ⊕ 3 sym4Std ⊕ sym4TwoDim ⊕ sym4SignStd`. -/
theorem nonempty_equiv_sym4Sl {k : Type*} [Field k] [CharZero k] :
    Nonempty ((sym4Sl k).Equiv
      ((sym4Triv k).prod ((sym4Std k).prod ((sym4Std k).prod ((sym4Std k).prod
        ((sym4TwoDim k).prod (sym4SignStd k))))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_sym4Sl two_ne_zero)

/-- `sl₄` has sign multiplicity `0`. -/
theorem signMultiplicity_sym4Sl {k : Type*} [Field k] [CharZero k] :
    signMultiplicity (sym4Sl k) = 0 := by
  rw [signMultiplicity_eq_of_character_eq (char_sym4Sl two_ne_zero)]; simp

/-- Dual character decomposition of `Sym²(⋀²(k[Fin 4]))^*` when `2 ≠ 0`. -/
theorem char_dual_symTwo_extTwo_sym4Perm {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    (((sym4Perm k).exteriorPower 2).symmetricPower 2).dual.character =
      (((sym4Triv k).prod (sym4Triv k)).prod
        (((sym4Std k).prod ((sym4Std k).prod (sym4Std k))).prod
          (((sym4TwoDim k).prod ((sym4TwoDim k).prod (sym4TwoDim k))).prod
            ((sym4SignStd k).prod (sym4Sign k))))).character := by
  rw [char_dual_sym4, char_symTwo_extTwo_sym4Perm h2]

/-- In characteristic zero, `(Sym²(⋀²(k[Fin 4])))^*` has the same decomposition and sign
multiplicity `1`. -/
theorem nonempty_equiv_dual_symTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    Nonempty ((((sym4Perm k).exteriorPower 2).symmetricPower 2).dual.Equiv
      (((sym4Triv k).prod (sym4Triv k)).prod
        (((sym4Std k).prod ((sym4Std k).prod (sym4Std k))).prod
          (((sym4TwoDim k).prod ((sym4TwoDim k).prod (sym4TwoDim k))).prod
            ((sym4SignStd k).prod (sym4Sign k)))))) :=
  Representation.nonempty_equiv_of_character_eq _ _ (char_dual_symTwo_extTwo_sym4Perm two_ne_zero)

/-- `(Sym²(⋀²(k[Fin 4])))^*` has sign multiplicity `1`. -/
theorem signMultiplicity_dual_symTwo_extTwo_sym4Perm {k : Type} [Field k] [CharZero k] :
    signMultiplicity (((sym4Perm k).exteriorPower 2).symmetricPower 2).dual = 1 := by
  rw [signMultiplicity_dual_sym4, signMultiplicity_symTwo_extTwo_sym4Perm]

end Sym4Identities

/-! ### 5. Arbitrary-Rank `k^r ⊕ sym4Std` and `k^{m-4} × k^4` Sign Multiplicities -/

section ArbitraryRank

/-- Character of `⋀⁴(k^r ⊕ sym4Std)` for any `r : ℕ` when `2 ≠ 0`. -/
theorem char_exteriorPower_four_trivial_prod_std {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (r : ℕ) (σ : Perm (Fin 4)) :
    (((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        4).character σ =
      (r.choose 4 : k) * (sym4Triv k).character σ +
        (r.choose 3 : k) * (sym4Std k).character σ +
        (r.choose 2 : k) * (sym4SignStd k).character σ +
        (r : k) * (sym4Sign k).character σ := by
  rw [char_exteriorPower_prod, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, char_trivial_exteriorPower,
    Module.finrank_fin_fun, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul]
  have h3 : ((3 : Fin 5) : ℕ) = 3 := by decide
  have h4' : ((4 : Fin 5) : ℕ) = 4 := by decide
  have h43 : 4 - ((3 : Fin 5) : ℕ) = 1 := by decide
  have h44 : 4 - ((4 : Fin 5) : ℕ) = 0 := by decide
  have h4 : ((sym4Std k).exteriorPower 4).character σ = 0 :=
    congrFun (char_sym4Std_exteriorPower_of_four_le (k := k) (le_refl 4)) σ
  rw [h43, h44, h3, h4', h4, congrFun char_sym4Std_exteriorPower_three σ,
    congrFun (char_sym4Std_exteriorPower_two h2) σ,
    congrFun (Representation.char_iso (sym4StdExteriorPowerOneEquiv k)) σ,
    congrFun (Representation.char_iso (sym4StdExteriorPowerZeroEquiv k)) σ]
  ring

private lemma char_directSum_const {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (n : ℕ) (ρ : Representation k G V) (g : G) :
    (Representation.directSum fun _ : Fin n ↦ ρ).character g = (n : k) * ρ.character g := by
  rw [Representation.char_directSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- In characteristic zero,
`⋀⁴(k^r ⊕ sym4Std) ≃ C(r, 4) sym4Triv ⊕ C(r, 3) sym4Std ⊕ C(r, 2) sym4SignStd ⊕ r sym4Sign`. -/
theorem nonempty_equiv_exteriorPower_four_trivial_prod_std {k : Type} [Field k] [CharZero k]
    (r : ℕ) :
    Nonempty
      ((((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        4).Equiv
        ((Representation.directSum fun _ : Fin (r.choose 4) ↦ sym4Triv k).prod
          ((Representation.directSum fun _ : Fin (r.choose 3) ↦ sym4Std k).prod
            ((Representation.directSum fun _ : Fin (r.choose 2) ↦ sym4SignStd k).prod
              (Representation.directSum fun _ : Fin r ↦ sym4Sign k))))) := by
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_exteriorPower_four_trivial_prod_std two_ne_zero]
  simp only [Representation.char_prod, char_directSum_const]; ring

/-- For every `r : ℕ`, `⋀⁴(k^r ⊕ sym4Std)` has sign multiplicity `r`. -/
theorem signMultiplicity_exteriorPower_four_trivial_prod_std {k : Type} [Field k] [CharZero k]
    (r : ℕ) :
    signMultiplicity
      (((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        4) = r := by
  obtain ⟨e⟩ := nonempty_equiv_exteriorPower_four_trivial_prod_std (k := k) r
  rw [signMultiplicity_eq_of_equiv e]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Character of `⋀²(k^r ⊕ sym4Std)` for any `r : ℕ` when `2 ≠ 0`. -/
theorem char_exteriorPower_two_trivial_prod_std {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (r : ℕ) (σ : Perm (Fin 4)) :
    (((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        2).character σ =
      (r.choose 2 : k) * (sym4Triv k).character σ +
        (r : k) * (sym4Std k).character σ +
        (sym4SignStd k).character σ := by
  rw [char_exteriorPower_prod, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, char_trivial_exteriorPower,
    Module.finrank_fin_fun, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul]
  rw [congrFun (char_sym4Std_exteriorPower_two h2) σ,
    congrFun (Representation.char_iso (sym4StdExteriorPowerOneEquiv k)) σ,
    congrFun (Representation.char_iso (sym4StdExteriorPowerZeroEquiv k)) σ]
  ring

/-- In characteristic zero,
`⋀²(k^r ⊕ sym4Std) ≃ C(r, 2) sym4Triv ⊕ r sym4Std ⊕ sym4SignStd`. -/
theorem nonempty_equiv_exteriorPower_two_trivial_prod_std {k : Type} [Field k] [CharZero k]
    (r : ℕ) :
    Nonempty
      ((((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        2).Equiv
        ((Representation.directSum fun _ : Fin (r.choose 2) ↦ sym4Triv k).prod
          ((Representation.directSum fun _ : Fin r ↦ sym4Std k).prod (sym4SignStd k)))) := by
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_exteriorPower_two_trivial_prod_std two_ne_zero]
  simp only [Representation.char_prod, char_directSum_const]; ring

/-- For every `r : ℕ`, `Sym²(⋀²(k^r ⊕ sym4Std))` has sign multiplicity `r`. -/
theorem signMultiplicity_symTwo_extTwo_trivial_prod_std {k : Type} [Field k] [CharZero k]
    (r : ℕ) :
    signMultiplicity
      ((((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
        2).symmetricPower 2) = r := by
  have hsq (j : SymmetricGroupFourClassIndex) :
      (((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Std k)).exteriorPower
          2).character (symmetricGroupFourClassData.rep j * symmetricGroupFourClassData.rep j) =
        (r.choose 2 : k) + (r : k) *
            (![3, 3, 3, 0, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) +
          (![3, 3, 3, 0, -1] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
    rw [char_exteriorPower_two_trivial_prod_std two_ne_zero, char_sym4Triv, rep_sq_sym4_values,
      rep_sq_sym4SignStd_values, mul_one]
  let vals : Fin 5 → k := fun i ↦
    (((r.choose 2 : k) + (r : k) * (![3, 1, -1, 0, -1] : Fin 5 → k) i +
        (![3, -1, -1, 0, 1] : Fin 5 → k) i) ^ 2 +
      ((r.choose 2 : k) + (r : k) * (![3, 3, 3, 0, -1] : Fin 5 → k) i +
        (![3, 3, 3, 0, -1] : Fin 5 → k) i)) / 2
  refine signMultiplicity_eq_of_rep_vals _ (vals 0) (vals 1) (vals 2) (vals 3) (vals 4) r
    (fun j ↦ ?_) ?_
  · rw [Representation.char_symmetricSquare _ _ two_ne_zero,
      char_exteriorPower_two_trivial_prod_std two_ne_zero, char_sym4Triv, mul_one,
      char_sym4Std_rep, char_sym4SignStd_rep, hsq]
    generalize j.cast numClasses_symmetricGroupFourClassData = i; fin_cases i <;> rfl
  · dsimp [vals]; norm_num; ring

/-- For `4 ≤ m`, `(k^{m-4} ⊕ k[Fin 4]) ≃ k^{m-3} ⊕ sym4Std` whenever `2 ≠ 0`. -/
noncomputable def trivialProdSym4PermEquiv {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {m : ℕ} (hm : 4 ≤ m) :
    ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod (sym4Perm k)).Equiv
      ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 3) → k)).prod (sym4Std k)) := by
  let e1 : ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod (sym4Perm k)).Equiv
      ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        ((sym4Triv k).prod (sym4Std k))) :=
    Representation.Equiv.mk
      (LinearEquiv.prodCongr (LinearEquiv.refl k _) (sym4PermEquivTrivProdStd h2).toLinearEquiv)
      fun g ↦ LinearMap.ext fun p ↦ Prod.ext rfl
        (LinearMap.congr_fun ((sym4PermEquivTrivProdStd h2).isIntertwining' g) p.2)
  have hm3 : m - 4 + 1 = m - 3 := by omega
  let eFin : ((Fin (m - 4) → k) × k) ≃ₗ[k] (Fin (m - 3) → k) :=
    ({ toFun := fun p ↦ Fin.snoc p.1 p.2
       invFun := fun f ↦ (Fin.init f, f (Fin.last (m - 4)))
       left_inv := fun ⟨v, c⟩ ↦ Prod.ext (by simp) (by simp)
       right_inv := fun f ↦ Fin.snoc_init_self f
       map_add' := fun _ _ ↦ by
         ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.snoc]
       map_smul' := fun _ _ ↦ by
         ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.snoc] } :
      ((Fin (m - 4) → k) × k) ≃ₗ[k] (Fin (m - 4 + 1) → k)).trans
      (LinearEquiv.funCongrLeft k k (finCongr hm3.symm))
  let e2 : ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        ((sym4Triv k).prod (sym4Std k))).Equiv
      ((Representation.trivial k (Perm (Fin 4)) (Fin (m - 3) → k)).prod (sym4Std k)) :=
    Representation.Equiv.mk
      (((LinearEquiv.prodAssoc k _ _ _).symm).trans
        (LinearEquiv.prodCongr eFin (LinearEquiv.refl k _)))
      fun _ ↦ by ext <;> rfl
  exact e1.trans e2

private noncomputable def trivialProdSym4FunPermEquiv (k : Type*) [CommRing k] (r : ℕ) :
    ((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4FunPerm k)).Equiv
      ((Representation.trivial k (Perm (Fin 4)) (Fin r → k)).prod (sym4Perm k)) :=
  Representation.Equiv.mk
    (LinearEquiv.prodCongr (LinearEquiv.refl k _) (sym4PermEquivFunPerm k).symm.toLinearEquiv)
    fun g ↦ LinearMap.ext fun p ↦ Prod.ext rfl
      (LinearMap.congr_fun ((sym4PermEquivFunPerm k).symm.isIntertwining' g) p.2)

/-- For `4 ≤ m`, `⋀⁴(k^{m-4} ⊕ k[Fin 4])` has sign multiplicity `m - 3`. -/
theorem signMultiplicity_exteriorPower_four_trivial_prod_sym4Perm {k : Type} [Field k]
    [CharZero k] {m : ℕ} (hm : 4 ≤ m) :
    signMultiplicity
      (((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        (sym4Perm k)).exteriorPower 4) = m - 3 := by
  rw [signMultiplicity_eq_of_equiv ((trivialProdSym4PermEquiv two_ne_zero hm).exteriorPower 4)]
  exact signMultiplicity_exteriorPower_four_trivial_prod_std (m - 3)

/-- For `4 ≤ m`, `Sym²(⋀²(k^{m-4} ⊕ k[Fin 4]))` has sign multiplicity `m - 3`. -/
theorem signMultiplicity_symTwo_extTwo_trivial_prod_sym4Perm {k : Type} [Field k]
    [CharZero k] {m : ℕ} (hm : 4 ≤ m) :
    signMultiplicity
      ((((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        (sym4Perm k)).exteriorPower 2).symmetricPower 2) = m - 3 := by
  rw [signMultiplicity_eq_of_equiv
    (((trivialProdSym4PermEquiv two_ne_zero hm).exteriorPower 2).symmetricPower 2)]
  exact signMultiplicity_symTwo_extTwo_trivial_prod_std (m - 3)

/-- For `4 ≤ m`, `⋀⁴(k^{m-4} ⊕ (Fin 4 → k))` with `sym4FunPerm` has sign multiplicity `m - 3`. -/
theorem signMultiplicity_exteriorPower_four_trivial_prod_sym4FunPerm {k : Type} [Field k]
    [CharZero k] {m : ℕ} (hm : 4 ≤ m) :
    signMultiplicity
      (((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        (sym4FunPerm k)).exteriorPower 4) = m - 3 := by
  rw [signMultiplicity_eq_of_equiv ((trivialProdSym4FunPermEquiv k (m - 4)).exteriorPower 4)]
  exact signMultiplicity_exteriorPower_four_trivial_prod_sym4Perm hm

/-- For `4 ≤ m`, `Sym²(⋀²(k^{m-4} ⊕ (Fin 4 → k)))` with `sym4FunPerm` has sign multiplicity
`m - 3`. -/
theorem signMultiplicity_symTwo_extTwo_trivial_prod_sym4FunPerm {k : Type} [Field k]
    [CharZero k] {m : ℕ} (hm : 4 ≤ m) :
    signMultiplicity
      ((((Representation.trivial k (Perm (Fin 4)) (Fin (m - 4) → k)).prod
        (sym4FunPerm k)).exteriorPower 2).symmetricPower 2) = m - 3 := by
  rw [signMultiplicity_eq_of_equiv
    (((trivialProdSym4FunPermEquiv k (m - 4)).exteriorPower 2).symmetricPower 2)]
  exact signMultiplicity_symTwo_extTwo_trivial_prod_sym4Perm hm

/-- Any trivial `S₄`-representation has `⋀⁴ U` of sign multiplicity `0` (covering `m < 4`). -/
theorem signMultiplicity_exteriorPower_four_trivial {k U : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U] :
    signMultiplicity ((Representation.trivial k (Perm (Fin 4)) U).exteriorPower 4) = 0 := by
  let c : k := ((finrank k U).choose 4 : k)
  refine signMultiplicity_eq_of_rep_vals (k := k) _ c c c c c 0 (fun j ↦ ?_) (by ring)
  rw [char_trivial_exteriorPower]; fin_cases j <;> rfl

/-- Any trivial `S₄`-representation has `Sym²(⋀² U)` of sign multiplicity `0` (covering `m < 4`). -/
theorem signMultiplicity_symTwo_extTwo_trivial {k : Type} {U : Type*} [Field k] [CharZero k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U] :
    signMultiplicity
      (((Representation.trivial k (Perm (Fin 4)) U).exteriorPower 2).symmetricPower 2) = 0 := by
  let c : k := (((finrank k U).choose 2 : k) ^ 2 + ((finrank k U).choose 2 : k)) / 2
  refine signMultiplicity_eq_of_rep_vals (k := k) _ c c c c c 0 (fun j ↦ ?_) (by ring)
  rw [Representation.char_symmetricSquare _ _ two_ne_zero, char_trivial_exteriorPower,
    char_trivial_exteriorPower]
  fin_cases j <;> rfl

end ArbitraryRank

end PaperLib.ExteriorPlethysm
