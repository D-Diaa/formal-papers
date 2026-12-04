module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.Norm.Units

import PaperLib.FieldTheory.IsAlgClosed.Projective
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Quasi-Algebraically Closed ($C_1$) Fields, Tsen's Theorem, and Étale Norm Surjectivity

Quasi-algebraically closed ($C_1$) fields in the sense of Chevalley, Tsen, and Lang: a field `K`
satisfies `Field.IsC1 K` when every homogeneous polynomial of positive degree `d` in `n > d`
variables over `K` admits a nonzero zero in `Fin n → K`.

We establish stability under ring and algebra equivalences, algebraically closed fields, finite
fields (via the Chevalley–Warning theorem), algebraic field extensions (via Lang's determinant
normic method and `TauCeti.Algebra.norm_rTensor`), projective hypersurface intersection over
algebraically closed fields (via Hilbert's Nullstellensatz and Krull's height theorem), Tsen's
theorem for rational function fields `RatFunc k` and arbitrary field extensions of transcendence
degree at most `1` over an algebraically closed field `k`, and surjectivity of algebra norms and
unit norms (`TauCeti.Algebra.normUnits`) for finite field extensions and nontrivial étale algebras
over $C_1$ fields, together with concrete positive and negative witnesses.

## Main declarations

- `Field.IsC1`, `Field.isC1_iff`: quasi-algebraically closed ($C_1$) field mixin and
  characterization.
- `RingEquiv.isC1`, `RingEquiv.isC1_iff`, `AlgEquiv.isC1`, `AlgEquiv.isC1_iff`: transfer of
  `Field.IsC1` across ring and algebra equivalences.
- `MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed`: common nonzero zero of `c < N`
  positive-degree homogeneous polynomials in `N` variables over an algebraically closed field.
- `Field.IsC1.of_isAlgClosed`, `Field.instIsC1OfIsAlgClosed`: algebraically closed fields are
  $C_1$.
- `Field.IsC1.of_finite`, `Field.instIsC1OfFinite`: finite fields are $C_1$ (Chevalley's theorem).
- `Field.IsC1.of_isAlgebraic`: algebraic extensions of $C_1$ fields are $C_1$ (Lang's theorem).
- `Field.IsC1.ratFunc`, `Field.instIsC1RatFunc`: rational function fields `RatFunc k` over an
  algebraically closed field `k` are $C_1$ (Tsen's theorem for `k(t)`).
- `Field.IsC1.of_trdeg_le_one`, `Field.IsC1.of_toENat_trdeg_le_one`: every field extension of
  transcendence degree at most `1` over an algebraically closed field is $C_1$ (full Tsen theorem).
- `Field.IsC1.exists_norm_eq`, `Field.IsC1.surjective_norm_of_etale`,
  `Field.IsC1.surjective_normUnits_of_etale`: surjectivity of field norms, nontrivial étale algebra
  norms, and finite étale unit norms over $C_1$ fields.
- `RatFunc.not_isAlgClosed`, `Field.exists_isC1_and_not_isAlgClosed`, `Real.not_isC1`,
  `Rat.not_isC1`: non-vacuity and non-tautology witnesses separating `IsAlgClosed`, `Field.IsC1`,
  and general fields.
-/

public section

open scoped TensorProduct IntermediateField

/-! ### Quasi-algebraically closed ($C_1$) fields and equivalence invariance -/

namespace Field

/-- A field `K` is quasi-algebraically closed ($C_1$) if every homogeneous polynomial of positive
degree `d` in `n > d` variables over `K` admits a nonzero zero in `Fin n → K`. -/
class IsC1 (K : Type*) [Field K] : Prop where
  /-- Every homogeneous polynomial of degree `0 < d < n` in `n` variables over `K` vanishes at some
  nonzero vector in `Fin n → K`. -/
  exists_ne_zero_eval_eq_zero :
    ∀ ⦃n d : ℕ⦄, 0 < d → d < n → ∀ ⦃f : MvPolynomial (Fin n) K⦄, f.IsHomogeneous d →
      ∃ v : Fin n → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0

/-- Characterization of quasi-algebraically closed ($C_1$) fields via homogeneous polynomials of
positive degree strictly less than the number of variables. -/
@[grind =]
theorem isC1_iff (K : Type*) [Field K] :
    IsC1 K ↔ ∀ ⦃n d : ℕ⦄, 0 < d → d < n → ∀ ⦃f : MvPolynomial (Fin n) K⦄,
      f.IsHomogeneous d → ∃ v : Fin n → K, v ≠ 0 ∧ MvPolynomial.eval v f = 0 :=
  ⟨fun h ↦ h.exists_ne_zero_eval_eq_zero, fun h ↦ ⟨h⟩⟩

end Field

section Equiv

/-- The $C_1$ property transfers along a ring equivalence of fields. -/
theorem _root_.RingEquiv.isC1 {K L : Type*} [Field K] [Field L] [Field.IsC1 K]
    (e : K ≃+* L) : Field.IsC1 L where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    obtain ⟨w, hw0, hweval⟩ := Field.IsC1.exists_ne_zero_eval_eq_zero hd hdn
      (hf.map (e.symm : L →+* K))
    refine ⟨e ∘ w, fun h ↦ hw0 (funext fun i ↦ e.injective (by simpa using congr_fun h i)), ?_⟩
    have hmap : MvPolynomial.map (e : K →+* L) (MvPolynomial.map (e.symm : L →+* K) f) = f := by
      rw [MvPolynomial.map_map, show (e : K →+* L).comp (e.symm : L →+* K) = .id L by ext; simp,
        MvPolynomial.map_id]
    calc MvPolynomial.eval (e ∘ w) f
      _ = MvPolynomial.eval₂ (e : K →+* L) ((e : K →+* L) ∘ w)
            (MvPolynomial.map (e.symm : L →+* K) f) := by
          conv_lhs => rw [← hmap, MvPolynomial.eval_map]
          rfl
      _ = e (MvPolynomial.eval w (MvPolynomial.map (e.symm : L →+* K) f)) :=
          (MvPolynomial.eval₂_comp (e : K →+* L) w (MvPolynomial.map (e.symm : L →+* K) f)).symm
      _ = 0 := by rw [hweval, map_zero]

/-- Two ring-equivalent fields are simultaneously $C_1$. -/
theorem _root_.RingEquiv.isC1_iff {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    Field.IsC1 K ↔ Field.IsC1 L := ⟨fun _ ↦ e.isC1, fun _ ↦ e.symm.isC1⟩

/-- The $C_1$ property transfers along an algebra equivalence of fields. -/
theorem _root_.AlgEquiv.isC1 {R K L : Type*} [CommSemiring R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] [Field.IsC1 K] (e : K ≃ₐ[R] L) : Field.IsC1 L := e.toRingEquiv.isC1

/-- Two algebra-equivalent fields are simultaneously $C_1$. -/
theorem _root_.AlgEquiv.isC1_iff {R K L : Type*} [CommSemiring R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] (e : K ≃ₐ[R] L) : Field.IsC1 K ↔ Field.IsC1 L := e.toRingEquiv.isC1_iff

end Equiv

/-! ### Projective hypersurface intersection and algebraically closed / finite $C_1$ fields -/

/-- Over an algebraically closed field `k`, any family of `c < N` homogeneous polynomials of
strictly positive degrees in `N` variables admits a common nonzero zero in `Fin N → k`. -/
theorem _root_.MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed
    {k : Type*} [Field k] [IsAlgClosed k] {c N : ℕ} (hcN : c < N)
    {d : Fin c → ℕ} (hd : ∀ i, 0 < d i)
    {F : Fin c → MvPolynomial (Fin N) k} (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (F i) = 0 :=
  IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt (by simpa using hcN) hd hF

namespace Field

/-- Every algebraically closed field is quasi-algebraically closed ($C_1$). -/
theorem IsC1.of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : Field.IsC1 K where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    obtain ⟨v, hv0, hvf⟩ := MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed
      (c := 1) (N := n) (by omega) (d := fun _ ↦ d) (fun _ ↦ hd) (F := fun _ ↦ f) (fun _ ↦ hf)
    exact ⟨v, hv0, hvf 0⟩

/-- Low-priority instance making every algebraically closed field a $C_1$ field. -/
instance (priority := 100) instIsC1OfIsAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    Field.IsC1 K := IsC1.of_isAlgClosed K

/-- **Chevalley's Theorem**: every finite field is quasi-algebraically closed ($C_1$). -/
theorem IsC1.of_finite (K : Type*) [Field K] [Finite K] : Field.IsC1 K where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    classical
    cases nonempty_fintype K
    let p := ringChar K
    have hp : 2 ≤ p := (CharP.char_is_prime K p).two_le
    have hdeg : f.totalDegree < Fintype.card (Fin n) := by
      simpa using lt_of_le_of_lt hf.totalDegree_le hdn
    have hdvd : p ∣ Fintype.card { x : Fin n → K // MvPolynomial.eval x f = 0 } :=
      char_dvd_card_solutions p hdeg
    let z0 : { x : Fin n → K // MvPolynomial.eval x f = 0 } :=
      ⟨0, by rw [MvPolynomial.eval_zero, hf.constantCoeff_eq_zero hd.ne']⟩
    have hcard : 1 < Fintype.card { x : Fin n → K // MvPolynomial.eval x f = 0 } :=
      lt_of_lt_of_le Nat.one_lt_two
        (hp.trans (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨z0⟩) hdvd))
    obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card hcard z0
    exact ⟨z.1, fun h ↦ hz (Subtype.ext h), z.2⟩

/-- Low-priority instance making every finite field a $C_1$ field. -/
instance (priority := 100) instIsC1OfFinite (K : Type*) [Field K] [Finite K] :
    Field.IsC1 K := IsC1.of_finite K

/-! ### Lang's algebraic extension theorem -/

section HomogeneityHelpers

private lemma basis_repr_sum_self_apply {ι R M : Type*} [Fintype ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (c : ι → R) (j : ι) :
    b.repr (∑ i : ι, c i • b i) j = c j := by
  classical
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [map_smul, Finsupp.smul_apply, b.repr_self_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij, smul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma tensorBasis_repr_one_tmul {K E σ : Type*} [CommRing K] [CommRing E] [Algebra K E]
    {m : ℕ} (b : Module.Basis (Fin m) K E) (e : E) (l : Fin m) :
    (Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr ((1 : MvPolynomial σ K) ⊗ₜ[K] e) l =
      MvPolynomial.C (b.repr e l) := by simp [MvPolynomial.algebraMap_eq]

private lemma tensorBasis_repr_isHomogeneous_one {K E σ : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {m : ℕ} (b : Module.Basis (Fin m) K E) (l : Fin m) :
    ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr (1 : MvPolynomial σ K ⊗[K] E) l)
      |>.IsHomogeneous 0 := by
  rw [Algebra.TensorProduct.one_def, tensorBasis_repr_one_tmul]
  exact MvPolynomial.isHomogeneous_C σ (b.repr 1 l)

private lemma tensorBasis_repr_mul_isHomogeneous {K E σ : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {m : ℕ} (b : Module.Basis (Fin m) K E)
    {z₁ z₂ : MvPolynomial σ K ⊗[K] E} {d₁ d₂ : ℕ}
    (hz₁ : ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr z₁ l).IsHomogeneous d₁)
    (hz₂ : ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr z₂ l).IsHomogeneous d₂) :
    ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr (z₁ * z₂) l)
      |>.IsHomogeneous (d₁ + d₂) := by
  let B := Algebra.TensorProduct.basis (MvPolynomial σ K) b
  have hB (j : Fin m) : B j = (1 : MvPolynomial σ K) ⊗ₜ[K] b j :=
    Algebra.TensorProduct.basis_apply (A := MvPolynomial σ K) (b := b) j
  intro l
  have hmul : z₁ * z₂ =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, (B.repr z₁ j₁ • B j₁) * (B.repr z₂ j₂ • B j₂) := by
    conv_lhs => rw [← B.sum_repr z₁, ← B.sum_repr z₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hrepr :
      B.repr (z₁ * z₂) l =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, B.repr ((B.repr z₁ j₁ • B j₁) * (B.repr z₂ j₂ • B j₂)) l := by
    rw [hmul, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, Finsupp.finsetSum_apply]
  rw [hrepr]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j₁ _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j₂ _ ↦ ?_
  have hterm :
      (B.repr z₁ j₁ • B j₁) * (B.repr z₂ j₂ • B j₂) =
        (B.repr z₁ j₁ * B.repr z₂ j₂) • ((1 : MvPolynomial σ K) ⊗ₜ[K] (b j₁ * b j₂)) := by
    rw [hB j₁, hB j₂, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [hterm, map_smul, Finsupp.smul_apply, tensorBasis_repr_one_tmul, smul_eq_mul, mul_comm]
  exact ((hz₁ j₁).mul (hz₂ j₂)).C_mul _

private lemma tensorBasis_repr_pow_isHomogeneous {K E σ : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {m : ℕ} (b : Module.Basis (Fin m) K E)
    {z : MvPolynomial σ K ⊗[K] E} {d : ℕ}
    (hz : ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr z l).IsHomogeneous d)
    (k : ℕ) :
    ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr (z ^ k) l)
      |>.IsHomogeneous (d * k) := by
  induction k with
  | zero => simpa using tensorBasis_repr_isHomogeneous_one b
  | succ k ih =>
    intro l
    rw [pow_succ, Nat.mul_succ]
    exact tensorBasis_repr_mul_isHomogeneous b ih hz l

private lemma tensorBasis_repr_prod_isHomogeneous {K E σ ι : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {m : ℕ} (b : Module.Basis (Fin m) K E) (s : Finset ι)
    (z : ι → MvPolynomial σ K ⊗[K] E) (d : ι → ℕ)
    (hz : ∀ i ∈ s, ∀ l,
      ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr (z i) l).IsHomogeneous (d i)) :
    ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr (∏ i ∈ s, z i) l)
      |>.IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensorBasis_repr_isHomogeneous_one b
  | @insert i s his ih =>
    intro l
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact tensorBasis_repr_mul_isHomogeneous b (hz i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)) l

private lemma norm_tensor_isHomogeneous {K E σ : Type*} [CommRing K] [CommRing E] [Algebra K E]
    {m d : ℕ} (b : Module.Basis (Fin m) K E) (z : MvPolynomial σ K ⊗[K] E)
    (hz : ∀ l, ((Algebra.TensorProduct.basis (MvPolynomial σ K) b).repr z l).IsHomogeneous d) :
    (Algebra.norm (MvPolynomial σ K) z).IsHomogeneous (m * d) := by
  let B := Algebra.TensorProduct.basis (MvPolynomial σ K) b
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_apply]
  have hM (l j : Fin m) : (Algebra.leftMulMatrix B z l j).IsHomogeneous d := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hBj : ∀ r, (B.repr (B j) r).IsHomogeneous 0 := fun r ↦ by
      rw [Algebra.TensorProduct.basis_apply, tensorBasis_repr_one_tmul]
      exact MvPolynomial.isHomogeneous_C σ _
    simpa using tensorBasis_repr_mul_isHomogeneous b hz hBj l
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have hprod : (∏ i : Fin m, Algebra.leftMulMatrix B z (τ i) i).IsHomogeneous (m * d) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ Algebra.leftMulMatrix B z (τ i) i)
        (fun _ ↦ d) (fun i _ ↦ hM (τ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;> simp [hτ, hprod, hprod.neg]

end HomogeneityHelpers

/-- **Lang's Algebraic Extension Theorem**: every algebraic field extension of a
quasi-algebraically closed ($C_1$) field is quasi-algebraically closed ($C_1$). -/
theorem IsC1.of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L] [Field.IsC1 K]
    [Algebra.IsAlgebraic K L] : Field.IsC1 L where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    classical
    let S : Finset L := f.support.image f.coeff
    let E : IntermediateField K L := IntermediateField.adjoin K (S : Set L)
    have hE_fin : FiniteDimensional K E :=
      IntermediateField.finiteDimensional_adjoin fun c _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := K) c).isIntegral
    let m := Module.finrank K E
    have hm_pos : 0 < m := Module.finrank_pos
    let b : Module.Basis (Fin m) K E := Module.finBasis K E
    have hmem (s : Fin n →₀ ℕ) (hs : s ∈ f.support) : f.coeff s ∈ E :=
      IntermediateField.subset_adjoin K (S : Set L) (Finset.mem_image_of_mem f.coeff hs)
    let f₀ : MvPolynomial (Fin n) E :=
      ∑ s ∈ f.support.attach, MvPolynomial.monomial s.1 ⟨f.coeff s.1, hmem s.1 s.2⟩
    have hf₀_map : MvPolynomial.map E.val.toRingHom f₀ = f := by
      simp only [f₀, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, IntermediateField.coe_val]
      rw [Finset.sum_attach f.support fun s ↦ MvPolynomial.monomial s (f.coeff s)]
      exact f.support_sum_monomial_coeff
    let R := MvPolynomial (Fin (n * m)) K
    let B := Algebra.TensorProduct.basis R b
    let x : Fin n → R ⊗[K] E := fun i ↦
      ∑ j : Fin m, MvPolynomial.X (finProdFinEquiv (i, j)) ⊗ₜ[K] b j
    have hx_hom (i : Fin n) (l : Fin m) : (B.repr (x i) l).IsHomogeneous 1 := by
      have hx_eq : x i = ∑ j : Fin m, (MvPolynomial.X (finProdFinEquiv (i, j)) : R) • B j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hx_eq, basis_repr_sum_self_apply B]
      exact MvPolynomial.isHomogeneous_X K (finProdFinEquiv (i, l))
    let ιE : E →+* R ⊗[K] E :=
      (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := E)).toRingHom
    let Ξ : R ⊗[K] E := MvPolynomial.eval₂ ιE x f₀
    have hΞ_hom : ∀ l, (B.repr Ξ l).IsHomogeneous d := by
      have hΞ_eq : Ξ = ∑ s ∈ f.support.attach,
          ((1 : R) ⊗ₜ[K] (⟨f.coeff s.1, hmem s.1 s.2⟩ : E)) * ∏ i : Fin n, x i ^ s.1 i := by
        simp only [Ξ, f₀, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, ιE,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ fun _ _ ↦ pow_zero _]
      intro l
      rw [hΞ_eq, map_sum, Finsupp.finsetSum_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ ?_
      have hcoeff_hom : ∀ r,
          (B.repr ((1 : R) ⊗ₜ[K] (⟨f.coeff s.1, hmem s.1 s.2⟩ : E)) r).IsHomogeneous 0 := fun r ↦ by
        rw [tensorBasis_repr_one_tmul]
        exact MvPolynomial.isHomogeneous_C _ _
      have hprod_hom : ∀ r, (B.repr (∏ i : Fin n, x i ^ s.1 i) r).IsHomogeneous d := fun r ↦ by
        simpa [one_mul, ← Finsupp.degree_eq_sum, Finsupp.degree_apply,
          ← hf.degree_eq_sum_deg_support s.2] using
          tensorBasis_repr_prod_isHomogeneous b Finset.univ (fun i ↦ x i ^ s.1 i)
            (fun i ↦ 1 * s.1 i) (fun i _ ↦ tensorBasis_repr_pow_isHomogeneous b (hx_hom i) (s.1 i))
            r
      simpa using tensorBasis_repr_mul_isHomogeneous b hcoeff_hom hprod_hom l
    let G : R := Algebra.norm R Ξ
    have hmd_lt : m * d < n * m := mul_comm m d ▸ Nat.mul_lt_mul_of_pos_right hdn hm_pos
    obtain ⟨y, hy0, hyeval⟩ := Field.IsC1.exists_ne_zero_eval_eq_zero
      (Nat.mul_pos hm_pos hd) hmd_lt (norm_tensor_isHomogeneous b Ξ hΞ_hom)
    let φ : R →ₐ[K] K := MvPolynomial.aeval y
    let ψ : R ⊗[K] E →ₐ[K] E :=
      (Algebra.TensorProduct.lid K E).toAlgHom.comp (Algebra.TensorProduct.rTensor E φ)
    have hnorm_zero : Algebra.norm K (ψ Ξ) = 0 := by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K E), TauCeti.Algebra.norm_rTensor]
      rwa [congr_fun (MvPolynomial.aeval_eq_eval y) G]
    have hψΞ : ψ Ξ = 0 := (Algebra.norm_eq_zero_iff_of_basis b).mp hnorm_zero
    let vE : Fin n → E := fun i ↦ ∑ j : Fin m, y (finProdFinEquiv (i, j)) • b j
    have hψ_eval : ψ Ξ = MvPolynomial.eval vE f₀ := by
      have hcomp : ψ.toRingHom.comp ιE = RingHom.id E := by ext e; simp [ψ, ιE]
      have hx_map : (fun i ↦ ψ.toRingHom (x i)) = vE := by
        ext i : 1
        simp only [x, ψ, φ, vE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
          AlgHom.comp_apply, Algebra.TensorProduct.rTensor, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have haev : (MvPolynomial.aeval y : R →ₐ[K] K) (MvPolynomial.X (finProdFinEquiv (i, j))) =
            y (finProdFinEquiv (i, j)) := MvPolynomial.aeval_X y _
        rw [haev]; rfl
      exact (MvPolynomial.hom_eval₂ f₀ ιE ψ.toRingHom x).trans
        (by rw [hcomp, hx_map, MvPolynomial.eval₂_id])
    have hvE_eval : MvPolynomial.eval vE f₀ = 0 := hψ_eval.symm.trans hψΞ
    refine ⟨E.val.toRingHom ∘ vE, ?_, ?_⟩
    · intro hv0
      apply hy0
      ext k
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      have hvEi : vE i = 0 := Subtype.ext (congr_fun hv0 i)
      have hrepr : y (finProdFinEquiv (i, j)) = b.repr (vE i) j :=
        (basis_repr_sum_self_apply b (fun c ↦ y (finProdFinEquiv (i, c))) j).symm
      rw [Pi.zero_apply, hrepr, hvEi, map_zero, Finsupp.zero_apply]
    · rw [← hf₀_map, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp E.val.toRingHom, hvE_eval,
        map_zero]

/-! ### Tsen's theorem for rational function fields and transcendence degree at most one -/

section TsenHelpers

private lemma poly_coeff_pow_isHomogeneous {R σ : Type*} [CommSemiring R]
    {P : Polynomial (MvPolynomial σ R)} {d : ℕ}
    (hP : ∀ r, (P.coeff r).IsHomogeneous d) (k : ℕ) :
    ∀ r, ((P ^ k).coeff r).IsHomogeneous (d * k) := by
  induction k with
  | zero => intro r; rcases eq_or_ne r 0 with rfl | hr <;>
      simp [Polynomial.coeff_one, *, MvPolynomial.isHomogeneous_one,
        MvPolynomial.isHomogeneous_zero]
  | succ k ih =>
    intro r
    rw [pow_succ, Nat.mul_succ, Polynomial.coeff_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ ↦ (ih ij.1).mul (hP ij.2)

private lemma poly_coeff_prod_isHomogeneous {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (P : ι → Polynomial (MvPolynomial σ R)) (d : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ r, ((P i).coeff r).IsHomogeneous (d i)) :
    ∀ r, ((∏ i ∈ s, P i).coeff r).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r; rcases eq_or_ne r 0 with rfl | hr <;>
      simp [Polynomial.coeff_one, *, MvPolynomial.isHomogeneous_one,
        MvPolynomial.isHomogeneous_zero]
  | @insert i s his ih =>
    intro r
    rw [Finset.prod_insert his, Finset.sum_insert his, Polynomial.coeff_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ ↦
      (hP i (Finset.mem_insert_self i s) ij.1).mul
        (ih (fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)) ij.2)

private lemma withBot_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ i ∈ s, (g i : WithBot ℕ)) = ((∑ i ∈ s, g i : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, ih]; rfl

end TsenHelpers

/-- **Tsen's Theorem for `RatFunc k`**: the rational function field in one variable over an
algebraically closed field `k` is quasi-algebraically closed ($C_1$). -/
theorem IsC1.ratFunc (k : Type*) [Field k] [IsAlgClosed k] : Field.IsC1 (RatFunc k) where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    classical
    let D : Polynomial k := ∏ s ∈ f.support, (f.coeff s).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ (f.coeff s).denom_ne_zero
    let numCoeff (s : Fin n →₀ ℕ) : Polynomial k :=
      if s ∈ f.support then (f.coeff s).num * ∏ t ∈ f.support.erase s, (f.coeff t).denom else 0
    let f₁ : MvPolynomial (Fin n) (Polynomial k) :=
      ∑ s ∈ f.support, MvPolynomial.monomial s (numCoeff s)
    have hf₁_map :
        MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) f₁ =
          MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) D) * f := by
      conv_rhs => rw [← f.support_sum_monomial_coeff]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
      congr 1
      have hprod : D = (f.coeff s).denom * ∏ t ∈ f.support.erase s, (f.coeff t).denom :=
        (Finset.mul_prod_erase f.support (fun t ↦ (f.coeff t).denom) hs).symm
      have hden : algebraMap (Polynomial k) (RatFunc k) (f.coeff s).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (f.coeff s).denom_ne_zero
      have hnum_eq :
          algebraMap (Polynomial k) (RatFunc k) (f.coeff s).num =
            algebraMap (Polynomial k) (RatFunc k) (f.coeff s).denom * f.coeff s :=
        (mul_div_cancel₀ _ hden).symm.trans (by rw [RatFunc.num_div_denom])
      have hnc : numCoeff s = (f.coeff s).num * ∏ t ∈ f.support.erase s, (f.coeff t).denom :=
        ite_eq_left_iff.mpr fun h ↦ absurd hs h
      rw [hnc, map_mul, hprod, map_mul, hnum_eq]; ring
    let B : ℕ := f₁.support.sup fun s ↦ (f₁.coeff s).natDegree
    let M : ℕ := B + 1
    let c : ℕ := d * M + B + 1
    let N : ℕ := n * (M + 1)
    have hcN : c < N := calc
      c = (d + 1) * (B + 1) := by ring
      _ ≤ n * (B + 1) := Nat.mul_le_mul_right (B + 1) hdn
      _ < n * (B + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = N := rfl
    let R := MvPolynomial (Fin N) k
    let ι : Polynomial k →+* Polynomial R := Polynomial.mapRingHom MvPolynomial.C
    let P : Fin n → Polynomial R := fun i ↦
      ∑ j : Fin (M + 1),
        Polynomial.C (MvPolynomial.X (finProdFinEquiv (i, j))) * Polynomial.X ^ (j : ℕ)
    have hP_deg (i : Fin n) : (P i).degree ≤ M :=
      (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
        (Polynomial.degree_C_mul_X_pow_le (j : ℕ) _).trans
          (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ j.2)))
    have hP_hom (i : Fin n) (r : ℕ) : ((P i).coeff r).IsHomogeneous 1 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_boole]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      split_ifs
      · exact MvPolynomial.isHomogeneous_X k _
      · exact MvPolynomial.isHomogeneous_zero (Fin N) k 1
    let Q : Polynomial R := MvPolynomial.eval₂ ι P f₁
    have hf₁_hom : f₁.IsHomogeneous d := MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦
      MvPolynomial.isHomogeneous_monomial _
        (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs))
    have hQ_eq : Q = ∑ s ∈ f₁.support, ι (f₁.coeff s) * ∏ i : Fin n, P i ^ s i := by
      simp only [Q, MvPolynomial.eval₂_eq']
    have hQ_deg : Q.degree ≤ (d * M + B : ℕ) := by
      rw [hQ_eq]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      have hι_deg : (ι (f₁.coeff s)).degree ≤ B :=
        Polynomial.degree_map_le.trans (Polynomial.degree_le_natDegree.trans
          (WithBot.coe_le_coe.mpr (Finset.le_sup (f := fun t ↦ (f₁.coeff t).natDegree) hs)))
      have hprod_deg : (∏ i : Fin n, P i ^ s i).degree ≤ (d * M : ℕ) := by
        refine (Polynomial.degree_prod_le _ _).trans ?_
        have hsum_cast :
            ∑ i : Fin n, s i • (M : WithBot ℕ) = ((∑ i : Fin n, s i * M : ℕ) : WithBot ℕ) := by
          rw [show ∑ i : Fin n, s i • (M : WithBot ℕ) = ∑ i : Fin n, ((s i * M : ℕ) : WithBot ℕ)
            from Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul]; rfl, withBot_coe_finset_sum]
        calc ∑ i : Fin n, (P i ^ s i).degree
          _ ≤ ∑ i : Fin n, s i • (M : WithBot ℕ) :=
              Finset.sum_le_sum fun i _ ↦ (Polynomial.degree_pow_le _ _).trans
                (nsmul_le_nsmul_right (hP_deg i) (s i))
          _ = (d * M : ℕ) := by
              rw [hsum_cast, ← Finset.sum_mul, ← Finsupp.degree_eq_sum, Finsupp.degree_apply,
                ← hf₁_hom.degree_eq_sum_deg_support hs]
      exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add hι_deg hprod_deg).trans_eq (congr_arg Nat.cast (Nat.add_comm B (d * M))))
    have hQ_hom (r : ℕ) : (Q.coeff r).IsHomogeneous d := by
      rw [hQ_eq, Polynomial.finsetSum_coeff]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      have hι_hom (t : ℕ) : ((ι (f₁.coeff s)).coeff t).IsHomogeneous 0 := by
        rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        exact MvPolynomial.isHomogeneous_C (Fin N) ((f₁.coeff s).coeff t)
      have hprod_hom (t : ℕ) : ((∏ i : Fin n, P i ^ s i).coeff t).IsHomogeneous d := by
        have hp := poly_coeff_prod_isHomogeneous Finset.univ (fun i ↦ P i ^ s i)
          (fun i ↦ 1 * s i) (fun i _ ↦ poly_coeff_pow_isHomogeneous (hP_hom i) (s i)) t
        have hsum1 : (∑ i : Fin n, 1 * s i) = d := by
          simp_rw [one_mul]
          rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hf₁_hom.degree_eq_sum_deg_support hs]
        rwa [hsum1] at hp
      rw [Polynomial.coeff_mul]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ ↦ by
        simpa using (hι_hom ij.1).mul (hprod_hom ij.2)
    obtain ⟨w, hw0, hweval⟩ := MvPolynomial.exists_ne_zero_eval_eq_zero_of_isAlgClosed
      hcN (d := fun _ : Fin c ↦ d) (fun _ ↦ hd) (F := fun r : Fin c ↦ Q.coeff r)
      (fun r ↦ hQ_hom r)
    let ev : Polynomial R →+* Polynomial k := Polynomial.mapRingHom (MvPolynomial.eval w)
    let p : Fin n → Polynomial k := ev ∘ P
    have hp_eval : MvPolynomial.eval p f₁ = 0 := by
      have hcomp : ev.comp ι = RingHom.id (Polynomial k) := by
        have hevC : (MvPolynomial.eval w).comp (MvPolynomial.C : k →+* R) = RingHom.id k := by
          ext a; exact MvPolynomial.eval_C a
        rw [show ev.comp ι = Polynomial.mapRingHom ((MvPolynomial.eval w).comp MvPolynomial.C) from
          Polynomial.mapRingHom_comp _ _, hevC, Polynomial.mapRingHom_id]
      have hevQ : MvPolynomial.eval p f₁ = ev Q :=
        ((MvPolynomial.hom_eval₂ f₁ ι ev P).trans (by rw [hcomp]; rfl)).symm
      rw [hevQ]
      ext r
      simp only [ev, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hr : r < c
      · exact hweval ⟨r, hr⟩
      · have hr_gt : d * M + B < r := by have : c = d * M + B + 1 := rfl; omega
        rw [Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_le_of_lt hQ_deg (WithBot.coe_lt_coe.mpr hr_gt)), map_zero]
    let v : Fin n → RatFunc k := algebraMap (Polynomial k) (RatFunc k) ∘ p
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      apply hw0
      ext idx
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hpi : p i = 0 := RatFunc.algebraMap_injective k (by simpa [v] using congr_fun hv0 i)
      have hcoeff := congr_arg (fun q ↦ q.coeff j) hpi
      have hj_eq : (p i).coeff j = w (finProdFinEquiv (i, j)) := by
        simp only [p, ev, P, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole,
          map_sum]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact MvPolynomial.eval_X (finProdFinEquiv (i, j))
        · intro b _ hb
          have hne : (j : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_zero]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
      simpa [hj_eq] using hcoeff
    · have hD_rf : algebraMap (Polynomial k) (RatFunc k) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
      have hmul : algebraMap (Polynomial k) (RatFunc k) D * MvPolynomial.eval v f = 0 := by
        calc algebraMap (Polynomial k) (RatFunc k) D * MvPolynomial.eval v f
          _ = MvPolynomial.eval v
                (MvPolynomial.C (algebraMap (Polynomial k) (RatFunc k) D) * f) := by simp [map_mul]
          _ = algebraMap (Polynomial k) (RatFunc k) (MvPolynomial.eval p f₁) := by
              rw [← hf₁_map, MvPolynomial.eval_map,
                ← MvPolynomial.eval₂_comp (algebraMap (Polynomial k) (RatFunc k))]
          _ = 0 := by rw [hp_eval, map_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hD_rf

/-- Rational function fields over an algebraically closed field are $C_1$. -/
instance instIsC1RatFunc (k : Type*) [Field k] [IsAlgClosed k] : Field.IsC1 (RatFunc k) :=
  IsC1.ratFunc k

/-- **Tsen's Theorem**: every field extension `K₀` of transcendence degree at most `1` over an
algebraically closed field `k` is quasi-algebraically closed ($C_1$). -/
theorem IsC1.of_trdeg_le_one {k K₀ : Type*} [Field k] [IsAlgClosed k] [Field K₀] [Algebra k K₀]
    (htr : Algebra.trdeg k K₀ ≤ 1) : Field.IsC1 K₀ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K₀
  have hsub : Subsingleton s :=
    Cardinal.le_one_iff_subsingleton.mp (hs.cardinalMk_eq_trdeg.trans_le htr)
  rcases isEmpty_or_nonempty s with hempty | hne
  · have halg : Algebra.IsAlgebraic k K₀ := hs.isEmpty_iff_isAlgebraic.mp hempty
    exact IsC1.of_isAlgebraic (K := k) (L := K₀)
  · obtain ⟨t⟩ := hne
    have hrange : Set.range ((↑) : s → K₀) = {(t : K₀)} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ congr_arg Subtype.val (Subsingleton.elim u t),
        fun hx ↦ ⟨t, hx.symm⟩⟩
    have halg : Algebra.IsAlgebraic k⟮(t : K₀)⟯ K₀ := hrange ▸ hs.isAlgebraic_field
    have hC1_sub : Field.IsC1 k⟮(t : K₀)⟯ :=
      (RatFunc.algEquivOfTranscendental (t : K₀) (hs.1.transcendental t)).isC1
    exact IsC1.of_isAlgebraic (K := k⟮(t : K₀)⟯) (L := K₀)

/-- `ℕ∞`-valued transcendence-degree formulation of Tsen's theorem: since `Cardinal.toENat` sends
every infinite cardinal to `⊤`, the bound `(Algebra.trdeg k K₀).toENat ≤ 1` is equivalent to
`Algebra.trdeg k K₀ ≤ 1` with no truncation hazard. -/
theorem IsC1.of_toENat_trdeg_le_one {k K₀ : Type*} [Field k] [IsAlgClosed k] [Field K₀]
    [Algebra k K₀] (htr : (Algebra.trdeg k K₀).toENat ≤ 1) : Field.IsC1 K₀ :=
  IsC1.of_trdeg_le_one (Cardinal.toENat_le_one.mp htr)

/-! ### Norm and unit-norm surjectivity over $C_1$ fields -/

section NormSurjectivity

private lemma norm_prod {R B₁ B₂ : Type*} [CommRing R] [Ring B₁] [Algebra R B₁]
    [Module.Free R B₁] [Module.Finite R B₁] [Ring B₂] [Algebra R B₂] [Module.Free R B₂]
    [Module.Finite R B₂] (x : B₁ × B₂) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have hmul : Algebra.lmul R (B₁ × B₂) x =
      (Algebra.lmul R B₁ x.1).prodMap (Algebra.lmul R B₂ x.2) := by ext y <;> rfl
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, hmul, LinearMap.det_prodMap]

private lemma norm_pi_fin {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (A : Fin k → Type*) [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
      [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] (x : Π i, A i),
      Algebra.norm R x = ∏ i : Fin k, Algebra.norm R (x i)
  | 0, A, _, _, _, _, x => by
    rw [Subsingleton.elim x 1, map_one, Finset.univ_eq_empty, Finset.prod_empty]
  | k + 1, A, _, _, _, _, x => by
    let e : (Π i : Fin (k + 1), A i) ≃ₐ[R] A 0 × (Π j : Fin k, A j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by ext <;> rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have heval : e x = (x 0, fun j : Fin k ↦ x j.succ) := rfl
    rw [← Algebra.norm_eq_of_algEquiv e, heval, norm_prod,
      norm_pi_fin k (fun j : Fin k ↦ A j.succ) (fun j : Fin k ↦ x j.succ), Fin.prod_univ_succ]

private lemma norm_pi {R I : Type*} [CommRing R] [Fintype I] (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)]
    [∀ i, Module.Finite R (A i)] (x : Π i, A i) :
    Algebra.norm R x = ∏ i : I, Algebra.norm R (x i) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  rw [← Algebra.norm_eq_of_algEquiv (AlgEquiv.piCongrLeft R A e.symm).symm,
    norm_pi_fin (Fintype.card I) (fun j ↦ A (e.symm j))]
  exact e.symm.prod_comp fun i ↦ Algebra.norm R (x i)

/-- Over a quasi-algebraically closed ($C_1$) field `K`, the field norm `Algebra.norm K : L →* K`
of every finite field extension `L / K` is surjective. -/
theorem IsC1.exists_norm_eq {K L : Type*} [Field K] [Field.IsC1 K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (c : K) : ∃ z : L, Algebra.norm K z = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, Algebra.norm_zero⟩
  let m := Module.finrank K L
  have hm_pos : 0 < m := Module.finrank_pos
  let b : Module.Basis (Fin m) K L := Module.finBasis K L
  let B := Algebra.TensorProduct.basis (MvPolynomial (Fin m) K) b
  let ξ : MvPolynomial (Fin m) K ⊗[K] L :=
    ∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) K) ⊗ₜ[K] b j
  have hξ_hom (l : Fin m) : (B.repr ξ l).IsHomogeneous 1 := by
    have hξ_eq : ξ = ∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) K) • B j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hξ_eq, basis_repr_sum_self_apply B]
    exact MvPolynomial.isHomogeneous_X _ l
  let Npoly : MvPolynomial (Fin m) K := Algebra.norm (MvPolynomial (Fin m) K) ξ
  have hN_hom : Npoly.IsHomogeneous m := by simpa using norm_tensor_isHomogeneous b ξ hξ_hom
  let H : MvPolynomial (Fin (m + 1)) K :=
    MvPolynomial.rename Fin.castSucc Npoly - MvPolynomial.C c * MvPolynomial.X (Fin.last m) ^ m
  have hH_hom : H.IsHomogeneous m :=
    hN_hom.rename_isHomogeneous.sub (MvPolynomial.isHomogeneous_C_mul_X_pow c (Fin.last m) m)
  obtain ⟨v, hv0, hveval⟩ :=
    Field.IsC1.exists_ne_zero_eval_eq_zero hm_pos (Nat.lt_succ_self m) hH_hom
  let x : Fin m → K := v ∘ Fin.castSucc
  let t : K := v (Fin.last m)
  have hnorm_sum : Algebra.norm K (∑ j : Fin m, x j • b j) = MvPolynomial.eval x Npoly := by
    have htmul :
        (Algebra.TensorProduct.lid K L) (∑ j : Fin m, x j ⊗ₜ[K] b j) = ∑ j : Fin m, x j • b j := by
      simp [map_sum]
    rw [← htmul, Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K L),
      b.norm_sum_tmul_eq_aeval, MvPolynomial.aeval_eq_eval]
  have heq : Algebra.norm K (∑ j : Fin m, x j • b j) = c * t ^ m :=
    hnorm_sum.trans (sub_eq_zero.mp (by simpa [H, x, t, MvPolynomial.eval_rename] using hveval))
  have ht0 : t ≠ 0 := fun ht ↦ hv0 <| funext <| Fin.lastCases ht fun j ↦ by
    have hsum0 : ∑ c : Fin m, x c • b c = 0 := by
      apply (Algebra.norm_eq_zero_iff_of_basis b).mp
      rw [heq, ht, zero_pow hm_pos.ne', mul_zero]
    change x j = 0
    rw [← basis_repr_sum_self_apply b x j, hsum0, map_zero, Finsupp.zero_apply]
  refine ⟨(algebraMap K L t)⁻¹ * ∑ j : Fin m, x j • b j, ?_⟩
  rw [map_mul, Algebra.norm_inv, Algebra.norm_algebraMap, heq]
  change (t ^ m)⁻¹ * (c * t ^ m) = c
  rw [mul_comm c, inv_mul_cancel_left₀ (pow_ne_zero m ht0)]

/-- Over a quasi-algebraically closed ($C_1$) field `K`, the algebra norm `Algebra.norm K : A →* K`
of every nontrivial étale `K`-algebra `A` is surjective. -/
theorem IsC1.surjective_norm_of_etale {K A : Type*} [Field K] [Field.IsC1 K] [CommRing A]
    [Algebra K A] [Algebra.Etale K A] [Nontrivial A] :
    Function.Surjective (Algebra.norm K : A →* K) := by
  classical
  obtain ⟨I, hI_fin, Ai, hAi_field, hAi_alg, e, hAi_finsep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  cases nonempty_fintype I
  have hAi_modfin (i : I) : Module.Finite K (Ai i) := (hAi_finsep i).1
  have hprod_nontriv : Nontrivial (Π i, Ai i) := e.symm.toRingHom.domain_nontrivial
  have hI_nonempty : Nonempty I := by
    by_contra! hI_empty; exact not_subsingleton (Π i, Ai i) inferInstance
  obtain ⟨i₀⟩ := hI_nonempty
  intro c
  obtain ⟨z, hz⟩ := IsC1.exists_norm_eq (K := K) (L := Ai i₀) c
  refine ⟨e.symm (Function.update 1 i₀ z), ?_⟩
  rw [← Algebra.norm_eq_of_algEquiv e, AlgEquiv.apply_symm_apply, norm_pi,
    Finset.prod_eq_single i₀]
  · simpa using hz
  · intro i _ hi; simp [hi]
  · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀

/-- Over a quasi-algebraically closed ($C_1$) field `K`, the unit-group norm homomorphism
`TauCeti.Algebra.normUnits K : Aˣ →* Kˣ` of every finite nontrivial étale `K`-algebra `A` is
surjective. -/
theorem IsC1.surjective_normUnits_of_etale {K A : Type*} [Field K] [Field.IsC1 K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [Algebra.Etale K A] [Nontrivial A] :
    Function.Surjective (TauCeti.Algebra.normUnits K : Aˣ →* Kˣ) := by
  intro u
  obtain ⟨a, ha⟩ := IsC1.surjective_norm_of_etale (K := K) (A := A) (u : K)
  have hdet_unit : IsUnit (Algebra.lmul K A a).det := ha ▸ u.isUnit
  obtain ⟨w, rfl⟩ := Algebra.lmul_isUnit_iff.mp
    ((LinearMap.isUnit_iff_isUnit_det (Algebra.lmul K A a)).mpr hdet_unit)
  exact ⟨w, Units.ext (by simp [ha])⟩

end NormSurjectivity

end Field

/-! ### Non-vacuity and non-tautology witnesses -/

/-- For every field `k`, the rational function field `RatFunc k` is not algebraically closed
(witnessed by `X ^ 2 - RatFunc.X`, whose roots would force `2 * deg a = 1 + 2 * deg b`). -/
theorem _root_.RatFunc.not_isAlgClosed (k : Type*) [Field k] : ¬ IsAlgClosed (RatFunc k) := by
  intro hclosed
  let P : Polynomial (RatFunc k) := Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc k)
  have hdeg : P.degree ≠ 0 := by rw [Polynomial.degree_X_pow_sub_C zero_lt_two]; decide
  obtain ⟨q, hq⟩ := @IsAlgClosed.exists_root (RatFunc k) _ hclosed P hdeg
  have hq2 : q ^ 2 = RatFunc.X := sub_eq_zero.mp (by simpa [P, Polynomial.IsRoot.def] using hq)
  let a : Polynomial k := q.num
  let b : Polynomial k := q.denom
  have hb0 : b ≠ 0 := q.denom_ne_zero
  have hb_rf : algebraMap (Polynomial k) (RatFunc k) b ≠ 0 := RatFunc.algebraMap_ne_zero hb0
  have hab :
      algebraMap (Polynomial k) (RatFunc k) a / algebraMap (Polynomial k) (RatFunc k) b = q :=
    RatFunc.num_div_denom q
  have heq_poly : a ^ 2 = Polynomial.X * b ^ 2 := RatFunc.algebraMap_injective k <| by
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X, ← hq2, ← hab, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hb_rf)]
  have hnat : (a ^ 2).natDegree = (Polynomial.X * b ^ 2).natDegree :=
    congr_arg Polynomial.natDegree heq_poly
  rw [Polynomial.natDegree_pow,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hb0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hnat
  omega

/-- There exists a field that is quasi-algebraically closed ($C_1$) yet not algebraically closed
(witnessed by `RatFunc (AlgebraicClosure ℚ)`). -/
theorem Field.exists_isC1_and_not_isAlgClosed :
    ∃ (K : Type) (_ : Field K), Field.IsC1 K ∧ ¬ IsAlgClosed K :=
  ⟨RatFunc (AlgebraicClosure ℚ), inferInstance, inferInstance, RatFunc.not_isAlgClosed _⟩

private lemma not_isC1_of_isStrictOrderedRing (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ Field.IsC1 K := by
  intro hC1
  let f : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2
  have hf : f.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 3) 2).add
      (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 3) 2)).add
      (MvPolynomial.isHomogeneous_X_pow (R := K) (2 : Fin 3) 2)
  obtain ⟨v, hv0, hveval⟩ :=
    Field.IsC1.exists_ne_zero_eval_eq_zero (by omega : 0 < 2) (by omega : 2 < 3) hf
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by simpa [f] using hveval
  have hnn : 0 ≤ v 0 ^ 2 ∧ 0 ≤ v 1 ^ 2 ∧ 0 ≤ v 2 ^ 2 :=
    ⟨sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)⟩
  have hz0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)

/-- The field `ℝ` of real numbers is not quasi-algebraically closed ($C_1$). -/
theorem _root_.Real.not_isC1 : ¬ Field.IsC1 ℝ := not_isC1_of_isStrictOrderedRing ℝ

/-- The field `ℚ` of rational numbers is not quasi-algebraically closed ($C_1$). -/
theorem _root_.Rat.not_isC1 : ¬ Field.IsC1 ℚ := not_isC1_of_isStrictOrderedRing ℚ

end
