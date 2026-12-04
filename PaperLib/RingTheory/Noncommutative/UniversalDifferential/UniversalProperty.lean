module

public import PaperLib.Algebra.DifferentialGraded.Ideal
public import PaperLib.RingTheory.Noncommutative.UniversalDifferential.Basic

/-!
# Universal Property, Functoriality, Augmentation, and Acyclicity of Universal Differential Forms

This module establishes the initial universal property, functoriality, canonical scalar
augmentation, and word-level contracting homotopy of the differential graded algebra
`(⨁ n, UniversalForms k A n, grading k A, differential k A)` of universal differential forms over a
possibly nonunital associative `k`-algebra `A`:

- **Universal differential lift**: every nonunital `k`-algebra homomorphism `ρ : A →ₙₐ[k] Ω` into
  degree zero of `(Ω, 𝒜, dΩ)` extends uniquely along `ι k A` to `liftDGAlgHom hΩ ρ hρ`, giving
  the equivalence `dgAlgHomEquiv`.
- **Functorial pushforward**: every `f : A →ₙₐ[k] B` induces `mapDGAlgHom k f`, agreeing degreewise
  with `UniversalForms.map k f n` and obeying `mapDGAlgHom_id` and `mapDGAlgHom_comp`.
- **Scalar augmentation**: the universal lift of `0 : A →ₙₐ[k] k` into `(k, 0)` defines
  `augmentation k A`, whose kernel consists of forms with vanishing degree-zero scalar part.
- **Contracting homotopy and acyclicity**: `contractingHomotopy k A` has degree `-1` and satisfies
  `s_A ∘ s_A = 0`, `ε ∘ s_A = 0`, and `d(s_A ξ) + s_A(d ξ) = ξ - ε(ξ) • 1`, proving acyclicity of
  the augmentation ideal and `H•(Ω•(A), d) ≃ₐ[k] k` concentrated in degree zero.
- **Nontrivial witnesses**: over `[CommRing k] [Nontrivial k]`, every `UniversalForms k k n` is
  nontrivial, `ι k k 1 ≠ 1`, and `DGAlgHom` out of `isDGAlgebra k k` separates morphisms.

## Main declarations

- `TauCeti.UniversalForms.liftUnitization`, `TauCeti.UniversalForms.liftComponent`,
  `TauCeti.UniversalForms.liftDGAlgHom`, `TauCeti.UniversalForms.dgAlgHomEquiv`: unitization
  extension, degree-`n` component map, universal lift, and Hom-set equivalence.
- `TauCeti.UniversalForms.mapDGAlgHom`: functorial `DGAlgHom` induced by `f : A →ₙₐ[k] B`.
- `TauCeti.UniversalForms.augmentation`, `TauCeti.UniversalForms.contractWord`,
  `TauCeti.UniversalForms.contractingHomotopy`: scalar augmentation and contracting homotopy.
- `TauCeti.UniversalForms.differential_contractingHomotopy_add_contractingHomotopy_differential`,
  `TauCeti.UniversalForms.isAcyclic_augmentation_twoSidedIdeal`,
  `TauCeti.UniversalForms.ker_d_succ_eq_range_d`, `TauCeti.UniversalForms.ker_d_zero_eq_span_one`,
  `TauCeti.UniversalForms.isQuasiIso_augmentation`, `TauCeti.UniversalForms.cohomologyAlgEquiv`:
  chain-homotopy identity, acyclicity, exactness, and `H•(Ω•(A), d) ≃ₐ[k] k`.
-/

@[expose] public section

open scoped DirectSum TensorProduct
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti.UniversalForms

universe u v w z

/-! ### Universal differential lift and initial universal property -/

section UniversalLift

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [Ring Ω] [Algebra k Ω]

/-- Unital `k`-algebra extension `ρ⁺ : Unitization k A →ₐ[k] Ω` of `ρ : A →ₙₐ[k] Ω`, sending
`(r, a)` to `algebraMap k Ω r + ρ a`. -/
noncomputable def liftUnitization (ρ : A →ₙₐ[k] Ω) : Unitization k A →ₐ[k] Ω :=
  Unitization.lift ρ

/-- Definitional equality for `UniversalForms.liftUnitization`. -/
theorem liftUnitization_def (ρ : A →ₙₐ[k] Ω) : liftUnitization ρ = Unitization.lift ρ := rfl

/-- Evaluation of `liftUnitization ρ` on `x : Unitization k A`: `algebraMap k Ω x.fst + ρ x.snd`. -/
@[simp, grind =]
theorem liftUnitization_apply (ρ : A →ₙₐ[k] Ω) (x : Unitization k A) :
    liftUnitization ρ x = algebraMap k Ω x.fst + ρ x.snd := rfl

/-- `liftUnitization ρ` extends `ρ` along the canonical embedding `A → Unitization k A`. -/
@[grind =]
theorem liftUnitization_inr (ρ : A →ₙₐ[k] Ω) (a : A) :
    liftUnitization ρ (a : Unitization k A) = ρ a := by simp [liftUnitization_apply]

/-- `liftUnitization ρ` maps `Unitization.inl r` to `algebraMap k Ω r`. -/
@[grind =]
theorem liftUnitization_inl (ρ : A →ₙₐ[k] Ω) (r : k) :
    liftUnitization ρ (Unitization.inl r : Unitization k A) = algebraMap k Ω r := by
  simp [liftUnitization_apply]

/-- `liftUnitization ρ` preserves the multiplicative identity `1 : Unitization k A`. -/
@[grind =]
theorem liftUnitization_one (ρ : A →ₙₐ[k] Ω) : liftUnitization ρ (1 : Unitization k A) = 1 :=
  map_one (liftUnitization ρ)

/-- When `ρ` lands in degree zero of `(Ω, 𝒜)`, `liftUnitization ρ` also lands in degree zero. -/
theorem liftUnitization_mem_zero {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {ρ : A →ₙₐ[k] Ω} (hρ : ∀ a, ρ a ∈ 𝒜 0) (x : Unitization k A) :
    liftUnitization ρ x ∈ 𝒜 0 := by
  rw [liftUnitization_apply]; exact add_mem (SetLike.algebraMap_mem_graded 𝒜 x.fst) (hρ x.snd)

/-- The degree-`n` `k`-linear component map `ρ̂ₙ : UniversalForms k A n →ₗ[k] Ω` sending a tensor
word `x da₁ ⋯ daₙ` to `ρ⁺(x) · dΩ(ρ a₁) ⋯ dΩ(ρ aₙ)`. -/
noncomputable def liftComponent (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (n : ℕ) :
    UniversalForms k A n →ₗ[k] Ω :=
  TensorProduct.lift <|
    (LinearMap.mul k Ω ∘ₗ (liftUnitization ρ).toLinearMap).compl₂ <|
      PiTensorProduct.lift <|
        (MultilinearMap.mkPiAlgebraFin k n Ω).compLinearMap
          fun _ : Fin n ↦ dΩ ∘ₗ LinearMap.ofClass ρ

/-- Definitional equality for `UniversalForms.liftComponent`. -/
theorem liftComponent_def (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (n : ℕ) :
    liftComponent dΩ ρ n =
      TensorProduct.lift (((LinearMap.mul k Ω ∘ₗ (liftUnitization ρ).toLinearMap).compl₂)
        (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n Ω).compLinearMap
          fun _ : Fin n ↦ dΩ ∘ₗ LinearMap.ofClass ρ))) := rfl

/-- Evaluation of `liftComponent` on a tensor word `word k A x a`. -/
@[simp, grind =]
theorem liftComponent_word (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (n : ℕ)
    (x : Unitization k A) (a : Fin n → A) :
    liftComponent dΩ ρ n (word k A x a) =
      liftUnitization ρ x * (List.ofFn fun i : Fin n ↦ dΩ (ρ (a i))).prod := by
  rw [liftComponent, word_def, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mul_apply',
    PiTensorProduct.lift.tprod]
  rfl

/-- Evaluation of `liftComponent` in degree zero on a word `word k A x a`. -/
@[grind =]
theorem liftComponent_zero_word (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (x : Unitization k A)
    (a : Fin 0 → A) : liftComponent dΩ ρ 0 (word k A x a) = liftUnitization ρ x := by
  rw [liftComponent_word, List.ofFn_zero, List.prod_nil, _root_.mul_one]

/-- Evaluation of `liftComponent` in degree zero via `zeroEquiv`. -/
theorem liftComponent_zero_apply (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (ω : UniversalForms k A 0) :
    liftComponent dΩ ρ 0 ω = liftUnitization ρ (zeroEquiv k A ω) := by
  induction ω using induction_on k A with
  | hword x a => rw [liftComponent_zero_word, zeroEquiv_word]
  | hadd ω η hω hη => rw [map_add, map_add, map_add, hω, hη]

/-- Appending a letter `b` multiplies the lifted form on the right by `dΩ (ρ b)`. -/
@[simp, grind =]
theorem liftComponent_snoc (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) (n : ℕ)
    (ω : UniversalForms k A n) (b : A) :
    liftComponent dΩ ρ (n + 1) (snoc k A n ω b) = liftComponent dΩ ρ n ω * dΩ (ρ b) := by
  induction ω using induction_on k A with
  | hword x a =>
    rw [snoc_word, liftComponent_word, liftComponent_word, _root_.mul_assoc]; congr 1
    have hfn : (List.ofFn fun i : Fin (n + 1) ↦ dΩ (ρ (Fin.snoc (α := fun _ ↦ A) a b i))) =
        (List.ofFn fun i : Fin n ↦ dΩ (ρ (a i))) ++ [dΩ (ρ b)] := by
      rw [List.ofFn_succ', List.concat_eq_append]; congr 1
      · congr 1; funext i; rw [Fin.snoc_castSucc]
      · simp only [Fin.snoc_last]
    rw [hfn, List.prod_append, List.prod_singleton]
  | hadd ω η hω hη => rw [map_add, LinearMap.add_apply, map_add, map_add, hω, hη, add_mul]

/-- Reindexing universal forms along an equality of degrees leaves `liftComponent` unchanged. -/
@[simp]
theorem liftComponent_cast (dΩ : Ω →ₗ[k] Ω) (ρ : A →ₙₐ[k] Ω) {n m : ℕ} (h : n = m)
    (ω : UniversalForms k A n) : liftComponent dΩ ρ m (cast k A h ω) = liftComponent dΩ ρ n ω := by
  subst h; rw [cast_refl]

section WithDGAlgebra

variable {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {dΩ : Ω →ₗ[k] Ω}

/-- Each component `liftComponent dΩ ρ n` maps `UniversalForms k A n` into `𝒜 n`. -/
theorem liftComponent_mem_grading (hΩ : IsDGAlgebra 𝒜 dΩ) {ρ : A →ₙₐ[k] Ω}
    (hρ : ∀ a, ρ a ∈ 𝒜 0) (n : ℕ) (ω : UniversalForms k A n) :
    liftComponent dΩ ρ n ω ∈ 𝒜 n := by
  induction ω using induction_on k A with
  | hword x a =>
    rw [liftComponent_word]
    have hprod : (List.ofFn fun i : Fin n ↦ dΩ (ρ (a i))).prod ∈ 𝒜 n := by
      simpa using SetLike.list_prod_ofFn_mem_graded (fun _ : Fin n ↦ (1 : ℤ))
        (fun i ↦ dΩ (ρ (a i))) fun i ↦ by simpa using hΩ.map_mem (hρ (a i))
    simpa only [zero_add] using SetLike.mul_mem_graded (liftUnitization_mem_zero hρ x) hprod
  | hadd ω η hω hη => rw [map_add]; exact add_mem hω hη

/-- The component maps `liftComponent dΩ ρ n` intertwine `UniversalForms.d` and `dΩ`. -/
theorem d_liftComponent (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (n : ℕ)
    (ω : UniversalForms k A n) :
    dΩ (liftComponent dΩ ρ n ω) = liftComponent dΩ ρ (n + 1) (d k A n ω) := by
  induction ω using induction_on k A with
  | hword x a =>
    rw [liftComponent_word, d_word, liftComponent_word, liftUnitization_one, _root_.one_mul,
      List.ofFn_succ, List.prod_cons, Fin.cons_zero]
    have hcycle : dΩ (List.ofFn fun i : Fin n ↦ dΩ (ρ (a i))).prod = 0 :=
      hΩ.mem_cycles.mp <| list_prod_mem fun _ hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact hΩ.map_mem_cycles _
    have htail : (List.ofFn fun i : Fin n ↦ dΩ (ρ (Fin.cons (α := fun _ ↦ A) x.snd a i.succ))) =
        List.ofFn fun i : Fin n ↦ dΩ (ρ (a i)) :=
      congrArg List.ofFn (funext fun i ↦
        congrArg (fun c ↦ dΩ (ρ c)) (Fin.cons_succ (α := fun _ ↦ A) x.snd a i))
    rw [htail, hΩ.toIsNonUnitalDGAlgebra.leibniz_of_map_eq_zero _ hcycle,
      liftUnitization_apply, map_add, hΩ.map_algebraMap, zero_add]
  | hadd ω η hω hη => rw [map_add, map_add, map_add, map_add, hω, hη]

private lemma liftComponent_mul_inr_word (hΩ : IsDGAlgebra 𝒜 dΩ) {ρ : A →ₙₐ[k] Ω}
    (hρ : ∀ a, ρ a ∈ 𝒜 0) :
    ∀ (n : ℕ) (ω : UniversalForms k A n) (b : A),
      liftComponent dΩ ρ n (mul k A n 0 ω (word k A (b : Unitization k A) Fin.elim0)) =
        liftComponent dΩ ρ n ω * ρ b
  | 0, ω, b => by
    rw [liftComponent_zero_apply, liftComponent_zero_apply, zeroEquiv_mul, zeroEquiv_word,
      _root_.map_mul, liftUnitization_inr]
  | n + 1, ω, b => by
    induction ω using induction_snoc k A with
    | hsnoc ω' a =>
      have ih := liftComponent_mul_inr_word hΩ hρ n ω' a
      rw [snoc_mul_word, Unitization.snd_inr, ← Unitization.inr_mul, Unitization.snd_inr,
        map_sub, liftComponent_snoc, liftComponent_snoc, liftComponent_snoc, ih,
        _root_.map_mul ρ a b, hΩ.toIsNonUnitalDGAlgebra.leibniz_of_mem_zero (hρ a) (ρ b),
        mul_add, _root_.mul_assoc, _root_.mul_assoc, add_sub_cancel_right]
    | hadd ω₁ ω₂ h₁ h₂ => rw [LinearMap.map_add₂, map_add, map_add, h₁, h₂, add_mul]

/-- `liftComponent dΩ ρ` converts Connes' graded product `UniversalForms.mul` into `*` on `Ω`. -/
theorem liftComponent_mul (hΩ : IsDGAlgebra 𝒜 dΩ) {ρ : A →ₙₐ[k] Ω}
    (hρ : ∀ a, ρ a ∈ 𝒜 0) {n m : ℕ} (ω : UniversalForms k A n) (η : UniversalForms k A m) :
    liftComponent dΩ ρ (n + m) (mul k A n m ω η) =
      liftComponent dΩ ρ n ω * liftComponent dΩ ρ m η := by
  induction m with
  | zero =>
    change liftComponent dΩ ρ n (mul k A n 0 ω η) =
      liftComponent dΩ ρ n ω * liftComponent dΩ ρ 0 η
    induction η using induction_on k A with
    | hword y a =>
      obtain rfl : a = Fin.elim0 := Subsingleton.elim _ _
      rw [word_eq_smul_one_add, map_add, map_smul, mul_one, map_add, map_smul, map_add, map_smul,
        liftComponent_zero_word, liftUnitization_one, liftComponent_zero_word,
        liftUnitization_inr, liftComponent_mul_inr_word hΩ hρ n ω y.snd, mul_add, mul_smul_comm,
        _root_.mul_one]
    | hadd η₁ η₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
  | succ m ih =>
    induction η using induction_snoc k A with
    | hsnoc η' b =>
      rw [mul_snoc]
      change liftComponent dΩ ρ ((n + m) + 1) (snoc k A (n + m) (mul k A n m ω η') b) =
        liftComponent dΩ ρ n ω * liftComponent dΩ ρ (m + 1) (snoc k A m η' b)
      rw [liftComponent_snoc, liftComponent_snoc, ih, _root_.mul_assoc]
    | hadd η₁ η₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]

/-- The **universal differential lift** `ρ̂ : DGAlgHom (isDGAlgebra k A) hΩ` extending a nonunital
`k`-algebra homomorphism `ρ : A →ₙₐ[k] Ω` with `∀ a, ρ a ∈ 𝒜 0` to a morphism of unital
differential graded `k`-algebras out of `(⨁ n, UniversalForms k A n, differential k A)`. -/
noncomputable def liftDGAlgHom (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω)
    (hρ : ∀ a, ρ a ∈ 𝒜 0) : DGAlgHom (isDGAlgebra k A) hΩ where
  toGradedAlgHom :=
    { toAlgHom := AlgHom.ofLinearMap (DirectSum.toModule k ℕ Ω (liftComponent dΩ ρ))
        (by rw [one_def, toModule_of, liftComponent_zero_word, liftUnitization_one])
        (fun x y ↦ by
          induction x using DirectSum.induction_on with
          | zero => rw [zero_mul, map_zero, zero_mul]
          | of n ω =>
            induction y using DirectSum.induction_on with
            | zero => rw [mul_zero, map_zero, mul_zero]
            | of m η =>
              rw [of_mul_of, toModule_of, toModule_of, toModule_of, liftComponent_mul hΩ hρ ω η]
            | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add]
          | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul])
      map_mem := fun {p x} hx ↦ by
        change DirectSum.toModule k ℕ Ω (liftComponent dΩ ρ) x ∈ 𝒜 p
        rcases eq_of_mem_grading hx with rfl | ⟨n, ω, rfl, rfl⟩
        · rw [map_zero]; exact zero_mem _
        · rw [toModule_of]; exact liftComponent_mem_grading hΩ hρ n ω }
  map_d' x := by
    change dΩ (DirectSum.toModule k ℕ Ω (liftComponent dΩ ρ) x) =
      DirectSum.toModule k ℕ Ω (liftComponent dΩ ρ) (differential k A x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of n ω =>
      rw [toModule_of, differential_of, toModule_of, d_liftComponent hΩ ρ n ω]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

/-- Underlying `LinearMap` characterization of `liftDGAlgHom`. -/
theorem liftDGAlgHom_def (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0) :
    (liftDGAlgHom hΩ ρ hρ).toGradedAlgHom.toAlgHom.toLinearMap =
      DirectSum.toModule k ℕ Ω (liftComponent dΩ ρ) := LinearMap.ext fun _ ↦ rfl

/-- On a homogeneous summand `DirectSum.of _ n ω`, `liftDGAlgHom hΩ ρ hρ` evaluates to
`liftComponent dΩ ρ n ω`. -/
@[simp, grind =]
theorem liftDGAlgHom_of (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0) (n : ℕ)
    (ω : UniversalForms k A n) :
    liftDGAlgHom hΩ ρ hρ (DirectSum.of _ n ω) = liftComponent dΩ ρ n ω :=
  toModule_of (liftComponent dΩ ρ) n ω

/-- On a degree-`n` tensor word `word k A x a`, `liftDGAlgHom hΩ ρ hρ` evaluates to
`liftUnitization ρ x * (List.ofFn fun i ↦ dΩ (ρ (a i))).prod`. -/
@[grind =]
theorem liftDGAlgHom_of_word (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0)
    (n : ℕ) (x : Unitization k A) (a : Fin n → A) :
    liftDGAlgHom hΩ ρ hρ (DirectSum.of _ n (word k A x a)) =
      liftUnitization ρ x * (List.ofFn fun i : Fin n ↦ dΩ (ρ (a i))).prod := by
  rw [liftDGAlgHom_of, liftComponent_word]

/-- The universal differential lift extends `ρ` along `UniversalForms.ι`. -/
@[simp, grind =]
theorem liftDGAlgHom_ι (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0) (a : A) :
    liftDGAlgHom hΩ ρ hρ (ι k A a) = ρ a := by
  rw [ι_apply, liftDGAlgHom_of_word, List.ofFn_zero, List.prod_nil, _root_.mul_one,
    liftUnitization_inr]

/-- Precomposing `liftDGAlgHom hΩ ρ hρ` with `ι k A` recovers `ρ`. -/
theorem liftDGAlgHom_comp_ι (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0) :
    (liftDGAlgHom hΩ ρ hρ).toGradedAlgHom.toAlgHom.toNonUnitalAlgHom.comp (ι k A) = ρ :=
  NonUnitalAlgHom.ext (liftDGAlgHom_ι hΩ ρ hρ)

/-- Uniqueness of the universal differential lift: any morphism `Φ : DGAlgHom (isDGAlgebra k A) hΩ`
agreeing with `ρ` along `ι k A` equals `liftDGAlgHom hΩ ρ hρ`. -/
theorem eq_liftDGAlgHom {hΩ : IsDGAlgebra 𝒜 dΩ} {ρ : A →ₙₐ[k] Ω} (hρ : ∀ a, ρ a ∈ 𝒜 0)
    {Φ : DGAlgHom (isDGAlgebra k A) hΩ} (hΦ : ∀ a, Φ (ι k A a) = ρ a) :
    Φ = liftDGAlgHom hΩ ρ hρ := by
  have hdeg : ∀ (n : ℕ) (ω : UniversalForms k A n),
      Φ (DirectSum.of _ n ω) = liftDGAlgHom hΩ ρ hρ (DirectSum.of _ n ω) := fun n ↦ by
    induction n with
    | zero =>
      intro ω; rw [of_zero_eq_smul_one_add_ι ω, map_add, map_smul, map_one, hΦ, map_add, map_smul,
        map_one, liftDGAlgHom_ι]
    | succ n ih =>
      intro ω; induction ω using induction_snoc k A with
      | hsnoc η b =>
        rw [of_snoc, _root_.map_mul, ← Φ.map_d, hΦ, _root_.map_mul,
          ← (liftDGAlgHom hΩ ρ hρ).map_d, liftDGAlgHom_ι, ih η]
      | hadd ω₁ ω₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  ext x; induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n ω => exact hdeg n ω
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]

/-- Two morphisms of differential graded `k`-algebras out of `(⨁ n, UniversalForms k A n, d)` are
equal if and only if they agree on `ι k A a` for every `a : A`. -/
theorem dgAlgHom_ext {hΩ : IsDGAlgebra 𝒜 dΩ}
    {Φ Ψ : DGAlgHom (UniversalForms.isDGAlgebra k A) hΩ} :
    Φ = Ψ ↔ ∀ a : A, Φ (UniversalForms.ι k A a) = Ψ (UniversalForms.ι k A a) := by
  refine ⟨fun h a ↦ by rw [h], fun h ↦ ?_⟩
  let ρΨ : A →ₙₐ[k] Ω := Ψ.toGradedAlgHom.toAlgHom.toNonUnitalAlgHom.comp (ι k A)
  have hρΨ : ∀ a, ρΨ a ∈ 𝒜 0 := fun a ↦ GradedFunLike.map_mem Ψ (ι_mem_grading a)
  exact (eq_liftDGAlgHom hρΨ h).trans (eq_liftDGAlgHom hρΨ (fun _ ↦ rfl)).symm

/-- **Universal Property of Universal Differential Forms**: for every `ρ : A →ₙₐ[k] Ω` with
`∀ a, ρ a ∈ 𝒜 0`, there exists a unique `Φ : DGAlgHom (isDGAlgebra k A) hΩ` extending `ρ`. -/
theorem existsUnique_dgAlgHom (hΩ : IsDGAlgebra 𝒜 dΩ) (ρ : A →ₙₐ[k] Ω) (hρ : ∀ a, ρ a ∈ 𝒜 0) :
    ∃! Φ : DGAlgHom (isDGAlgebra k A) hΩ, ∀ a : A, Φ (ι k A a) = ρ a :=
  ⟨liftDGAlgHom hΩ ρ hρ, liftDGAlgHom_ι hΩ ρ hρ, fun _ hΦ ↦ eq_liftDGAlgHom hρ hΦ⟩

variable (k A) in
/-- **Universal Bijection for Universal Differential Forms**: precomposition with `ι k A` defines
an equivalence between `DGAlgHom (isDGAlgebra k A) hΩ` and `{ρ : A →ₙₐ[k] Ω // ∀ a, ρ a ∈ 𝒜 0}`. -/
noncomputable def dgAlgHomEquiv (hΩ : IsDGAlgebra 𝒜 dΩ) :
    DGAlgHom (isDGAlgebra k A) hΩ ≃ {ρ : A →ₙₐ[k] Ω // ∀ a, ρ a ∈ 𝒜 0} where
  toFun Φ := ⟨Φ.toGradedAlgHom.toAlgHom.toNonUnitalAlgHom.comp (ι k A),
    fun a ↦ GradedFunLike.map_mem Φ (ι_mem_grading a)⟩
  invFun ρ := liftDGAlgHom hΩ ρ.1 ρ.2
  left_inv Φ := (eq_liftDGAlgHom (fun a ↦ GradedFunLike.map_mem Φ (ι_mem_grading a))
    (fun _ ↦ rfl)).symm
  right_inv ρ := Subtype.ext (liftDGAlgHom_comp_ι hΩ ρ.1 ρ.2)

/-- Underlying nonunital `k`-algebra homomorphism of `dgAlgHomEquiv k A hΩ Φ`. -/
@[simp]
theorem coe_dgAlgHomEquiv_apply (hΩ : IsDGAlgebra 𝒜 dΩ) (Φ : DGAlgHom (isDGAlgebra k A) hΩ) :
    (dgAlgHomEquiv k A hΩ Φ : A →ₙₐ[k] Ω) =
      Φ.toGradedAlgHom.toAlgHom.toNonUnitalAlgHom.comp (ι k A) := rfl

/-- Pointwise evaluation of `dgAlgHomEquiv k A hΩ Φ` at `a : A` equals `Φ (ι k A a)`. -/
theorem dgAlgHomEquiv_apply_apply (hΩ : IsDGAlgebra 𝒜 dΩ) (Φ : DGAlgHom (isDGAlgebra k A) hΩ)
    (a : A) : (dgAlgHomEquiv k A hΩ Φ : A →ₙₐ[k] Ω) a = Φ (ι k A a) := rfl

/-- The inverse of `dgAlgHomEquiv k A hΩ` sends `ρ` to the universal lift
`liftDGAlgHom hΩ ρ.1 ρ.2`. -/
@[simp]
theorem dgAlgHomEquiv_symm_apply (hΩ : IsDGAlgebra 𝒜 dΩ)
    (ρ : {ρ : A →ₙₐ[k] Ω // ∀ a, ρ a ∈ 𝒜 0}) :
    (dgAlgHomEquiv k A hΩ).symm ρ = liftDGAlgHom hΩ ρ.1 ρ.2 := rfl

end WithDGAlgebra

end UniversalLift

/-! ### Functorial pushforward as a morphism of differential graded algebras -/

section FunctorialMap

variable (k : Type u) {A : Type v} {B : Type w} {C : Type z} [CommRing k]
  [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [NonUnitalRing B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]
  [NonUnitalRing C] [Module k C] [IsScalarTower k C C] [SMulCommClass k C C]

/-- The functorial pushforward `Ω•(f) : DGAlgHom (isDGAlgebra k A) (isDGAlgebra k B)` of universal
differential forms along `f : A →ₙₐ[k] B`, assembled degreewise from `UniversalForms.map k f n`. -/
noncomputable def mapDGAlgHom (f : A →ₙₐ[k] B) :
    DGAlgHom (isDGAlgebra k A) (isDGAlgebra k B) where
  toGradedAlgHom :=
    { toAlgHom := AlgHom.ofLinearMap
        (DirectSum.toModule k ℕ _ fun n ↦ DirectSum.lof k ℕ (UniversalForms k B) n ∘ₗ map k f n)
        (by
          rw [one_def, one_def, toModule_of, LinearMap.comp_apply, DirectSum.lof_eq_of, map_word,
            map_one]
          exact congrArg (DirectSum.of _ 0) (congrArg (word k B 1) (Subsingleton.elim _ _)))
        (fun x y ↦ by
          induction x using DirectSum.induction_on with
          | zero => rw [zero_mul, map_zero, zero_mul]
          | of n ω =>
            induction y using DirectSum.induction_on with
            | zero => rw [mul_zero, map_zero, mul_zero]
            | of m η =>
              rw [of_mul_of, toModule_of, toModule_of, toModule_of]
              simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, of_mul_of, map_mul]
            | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add]
          | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul])
      map_mem := fun {p x} hx ↦ by
        change (DirectSum.toModule k ℕ _ fun n ↦
          DirectSum.lof k ℕ (UniversalForms k B) n ∘ₗ map k f n) x ∈ grading k B p
        rcases eq_of_mem_grading hx with rfl | ⟨n, ω, rfl, rfl⟩
        · rw [map_zero]; exact zero_mem _
        · rw [toModule_of, LinearMap.comp_apply, DirectSum.lof_eq_of]
          exact of_mem_grading (map k f n ω) }
  map_d' x := by
    change differential k B
      ((DirectSum.toModule k ℕ _ fun m ↦
        DirectSum.lof k ℕ (UniversalForms k B) m ∘ₗ map k f m) x) =
      (DirectSum.toModule k ℕ _ fun m ↦
        DirectSum.lof k ℕ (UniversalForms k B) m ∘ₗ map k f m) (differential k A x)
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | of n ω =>
      simp only [toModule_of, LinearMap.comp_apply, DirectSum.lof_eq_of, differential_of, map_d]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

/-- Underlying `LinearMap` characterization of `mapDGAlgHom`. -/
theorem mapDGAlgHom_def (f : A →ₙₐ[k] B) :
    (mapDGAlgHom k f).toGradedAlgHom.toAlgHom.toLinearMap =
      DirectSum.toModule k ℕ _ fun n ↦ DirectSum.lof k ℕ (UniversalForms k B) n ∘ₗ map k f n :=
  LinearMap.ext fun _ ↦ rfl

/-- Degreewise evaluation of `mapDGAlgHom k f`: on `DirectSum.of _ n ω` it acts by `map k f n ω`. -/
@[simp, grind =]
theorem mapDGAlgHom_of (f : A →ₙₐ[k] B) (n : ℕ) (ω : UniversalForms k A n) :
    mapDGAlgHom k f (DirectSum.of _ n ω) = DirectSum.of _ n (map k f n ω) :=
  (toModule_of (fun m ↦ DirectSum.lof k ℕ (UniversalForms k B) m ∘ₗ map k f m) n ω).trans <| by
    rw [LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- Intertwining of `mapDGAlgHom` and `UniversalForms.ι`: `Ω•(f) (ι_A a) = ι_B (f a)`. -/
@[simp, grind =]
theorem mapDGAlgHom_ι (f : A →ₙₐ[k] B) (a : A) :
    mapDGAlgHom k f (ι k A a) = ι k B (f a) := by
  rw [ι_apply, mapDGAlgHom_of, map_word, Unitization.map_inr, ι_apply]
  exact congrArg (DirectSum.of _ 0) (congrArg (word k B _) (Subsingleton.elim _ _))

/-- Composing `mapDGAlgHom k f` with `ι k A` gives `(ι k B).comp f`. -/
theorem mapDGAlgHom_comp_ι (f : A →ₙₐ[k] B) :
    (mapDGAlgHom k f).toGradedAlgHom.toAlgHom.toNonUnitalAlgHom.comp (ι k A) =
      (ι k B).comp f :=
  NonUnitalAlgHom.ext (mapDGAlgHom_ι k f)

/-- `mapDGAlgHom k f` coincides with the universal differential lift of `(ι k B).comp f`. -/
theorem mapDGAlgHom_eq_liftDGAlgHom (f : A →ₙₐ[k] B) :
    mapDGAlgHom k f =
      liftDGAlgHom (isDGAlgebra k B) ((ι k B).comp f) (fun a ↦ ι_mem_grading (f a)) :=
  eq_liftDGAlgHom (fun a ↦ ι_mem_grading (f a)) (mapDGAlgHom_ι k f)

/-- Functoriality on identities: `mapDGAlgHom k (NonUnitalAlgHom.id k A) = DGAlgHom.id _`. -/
@[simp]
theorem mapDGAlgHom_id :
    mapDGAlgHom k (NonUnitalAlgHom.id k A) = DGAlgHom.id (isDGAlgebra k A) := by
  rw [dgAlgHom_ext]; intro a
  rw [mapDGAlgHom_ι, NonUnitalAlgHom.coe_id, id_eq, DGAlgHom.id_apply]

/-- Functoriality of `mapDGAlgHom` on compositions of nonunital algebra homomorphisms. -/
theorem mapDGAlgHom_comp (f : A →ₙₐ[k] B) (g : B →ₙₐ[k] C) :
    mapDGAlgHom k (g.comp f) = (mapDGAlgHom k g).comp (mapDGAlgHom k f) := by
  rw [dgAlgHom_ext]; intro a
  rw [mapDGAlgHom_ι, NonUnitalAlgHom.comp_apply, DGAlgHom.comp_apply, mapDGAlgHom_ι, mapDGAlgHom_ι]

end FunctorialMap

/-! ### Canonical scalar augmentation and augmentation ideal -/

section Augmentation

variable (k : Type u) (A : Type v) [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- The canonical **scalar augmentation** `ε_{Ω(A)} : DGAlgAugmentation (isDGAlgebra k A)`, defined
as the universal differential lift of `0 : A →ₙₐ[k] k` into `(k, trivialGrading k k, 0)`. -/
noncomputable def augmentation : DGAlgAugmentation (isDGAlgebra k A) :=
  liftDGAlgHom (isDGAlgebra_trivialGrading k) (0 : A →ₙₐ[k] k)
    (fun _ ↦ (mem_trivialGrading_iff k k).mpr (Or.inl rfl))

/-- Definitional equality identifying `augmentation k A` with the universal lift of `0`. -/
theorem augmentation_def :
    augmentation k A = liftDGAlgHom (isDGAlgebra_trivialGrading k) (0 : A →ₙₐ[k] k)
      (fun _ ↦ (mem_trivialGrading_iff k k).mpr (Or.inl rfl)) := rfl

variable {k A}

/-- In degree zero, `augmentation k A` extracts the scalar part `(zeroEquiv k A ω).fst`. -/
@[simp, grind =]
theorem augmentation_of_zero (ω : UniversalForms k A 0) :
    augmentation k A (DirectSum.of _ 0 ω) = (zeroEquiv k A ω).fst := by
  rw [augmentation_def, liftDGAlgHom_of, liftComponent_zero_apply, liftUnitization_apply,
    Algebra.algebraMap_self_apply, NonUnitalAlgHom.zero_apply, add_zero]

/-- On a degree-zero word `word k A x a`, `augmentation k A` evaluates to `x.fst`. -/
@[grind =]
theorem augmentation_of_zero_word (x : Unitization k A) (a : Fin 0 → A) :
    augmentation k A (DirectSum.of _ 0 (word k A x a)) = x.fst := by
  rw [augmentation_of_zero, zeroEquiv_word]

/-- `augmentation k A` vanishes on every form of positive degree `n + 1`. -/
@[simp, grind =]
theorem augmentation_of_succ (n : ℕ) (ω : UniversalForms k A (n + 1)) :
    augmentation k A (DirectSum.of _ (n + 1) ω) = 0 := by
  rw [augmentation_def, liftDGAlgHom_of]
  induction ω using induction_on k A with
  | hword x a =>
    rw [liftComponent_word, List.ofFn_succ, List.prod_cons, LinearMap.zero_apply, zero_mul,
      mul_zero]
  | hadd ω₁ ω₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

/-- `augmentation k A` vanishes on `ι k A a` for every `a : A`. -/
@[simp, grind =]
theorem augmentation_ι (a : A) : augmentation k A (ι k A a) = 0 := by
  rw [augmentation_def, liftDGAlgHom_ι, NonUnitalAlgHom.zero_apply]

/-- `augmentation k A` maps `1` to `1`. -/
@[simp, grind =]
theorem augmentation_one : augmentation k A 1 = 1 :=
  map_one (augmentation k A)

variable (k A) in
/-- Underlying `k`-linear map characterization of `augmentation k A`: the universal lift of
`0 : A →ₙₐ[k] k` coincides with the degreewise scalar projection vanishing in positive degrees and
extracting `(zeroEquiv k A ω).fst` in degree `0`. -/
theorem augmentation_toLinearMap_eq :
    (augmentation k A).toGradedAlgHom.toAlgHom.toLinearMap =
      DirectSum.toModule k ℕ k (fun
        | 0 => (Unitization.fstHom k A).toLinearMap ∘ₗ (zeroEquiv k A).toLinearMap
        | _ + 1 => 0) := by
  refine DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun ω ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lof_eq_of]
  rcases m with _ | m
  · change augmentation k A (DirectSum.of _ 0 ω) = _
    rw [augmentation_of_zero]; rfl
  · change augmentation k A (DirectSum.of _ (m + 1) ω) = 0
    exact augmentation_of_succ m ω

/-- On an arbitrary `ξ`, `augmentation k A ξ` is the scalar part of `ξ 0`. -/
theorem augmentation_apply (ξ : ⨁ n, UniversalForms k A n) :
    augmentation k A ξ = (zeroEquiv k A (ξ 0)).fst := by
  induction ξ using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, map_zero, Unitization.fst_zero]
  | of m ω =>
    rcases m with _ | m
    · rw [augmentation_of_zero, DirectSum.of_eq_same]
    · rw [augmentation_of_succ, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m).symm, map_zero,
        Unitization.fst_zero]
  | add x y hx hy => rw [map_add, hx, hy, DirectSum.add_apply, map_add, Unitization.fst_add]

/-- Membership in `(augmentation k A).augmentationIdeal` holds iff `(zeroEquiv k A (ξ 0)).fst`
vanishes. -/
theorem mem_augmentationIdeal_iff {ξ : ⨁ n, UniversalForms k A n} :
    ξ ∈ (augmentation k A).augmentationIdeal ↔ (zeroEquiv k A (ξ 0)).fst = 0 := by
  rw [(augmentation k A).mem_augmentationIdeal, augmentation_apply]

/-- Membership in `(augmentation k A).twoSidedIdeal` holds iff `(zeroEquiv k A (ξ 0)).fst = 0`. -/
theorem mem_augmentation_twoSidedIdeal_iff {ξ : ⨁ n, UniversalForms k A n} :
    ξ ∈ (augmentation k A).twoSidedIdeal ↔ (zeroEquiv k A (ξ 0)).fst = 0 := by
  rw [(augmentation k A).mem_twoSidedIdeal, augmentation_apply]

variable (k A) in
/-- Canonical `k`-linear direct-sum splitting
`(⨁ n, UniversalForms k A n) ≃ₗ[k] k × (augmentation k A).augmentationIdeal`. -/
noncomputable def augmentationSplitLinearEquiv :
    (⨁ n, UniversalForms k A n) ≃ₗ[k] k × (augmentation k A).augmentationIdeal :=
  (augmentation k A).splitLinearEquiv

/-- Evaluation of `augmentationSplitLinearEquiv k A` on `ξ`: its scalar augmentation and
reduced part. -/
@[simp]
theorem augmentationSplitLinearEquiv_apply (ξ : ⨁ n, UniversalForms k A n) :
    augmentationSplitLinearEquiv k A ξ = (augmentation k A ξ, (augmentation k A).reducedPart ξ) :=
  DGAlgAugmentation.splitLinearEquiv_apply (augmentation k A) ξ

/-- The inverse of `augmentationSplitLinearEquiv k A` reassembles `(r, y)` as `r • 1 + y`. -/
@[simp]
theorem augmentationSplitLinearEquiv_symm_apply (p : k × (augmentation k A).augmentationIdeal) :
    (augmentationSplitLinearEquiv k A).symm p = p.1 • 1 + p.2 := by
  rw [augmentationSplitLinearEquiv, DGAlgAugmentation.splitLinearEquiv_symm_apply,
    Algebra.algebraMap_eq_smul_one]

end Augmentation

/-! ### Word contracting homotopy and acyclicity -/

section ContractingHomotopy

section AbstractAugmentationHelpers

private lemma isQuasiIso_of_isAcyclic_augmentation {R Ω : Type*} [CommRing R] [Ring Ω]
    [Algebra R Ω] {𝒜 : ℤ → Submodule R Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[R] Ω}
    {hΩ : IsDGAlgebra 𝒜 d} (ε : DGAlgAugmentation hΩ)
    (hac : IsDGIdeal.IsAcyclic d ε.twoSidedIdeal) : DGAlgHom.IsQuasiIso ε := by
  let hI : IsDGIdeal 𝒜 d (TwoSidedIdeal.ker ε) := ε.isDGIdeal_ker
  let _ := GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (TwoSidedIdeal.ker ε).asIdeal
    hI.isHomogeneous
  have hker_eq : TwoSidedIdeal.ker ε = ε.twoSidedIdeal :=
    TwoSidedIdeal.ext fun _ ↦ (TwoSidedIdeal.mem_ker ε).trans ε.mem_twoSidedIdeal.symm
  have hq_quot : DGAlgHom.IsQuasiIso (IsDGIdeal.quotientDGAlgHom hΩ (TwoSidedIdeal.ker ε)) :=
    (IsDGIdeal.isQuasiIso_quotientDGAlgHom_iff hΩ (TwoSidedIdeal.ker ε)).mpr (hker_eq ▸ hac)
  let e := ε.quotientKerEquivOfSurjective ε.surjective
  rw [← ε.toDGAlgHom_quotientKerEquivOfSurjective_comp_quotientDGAlgHom ε.surjective]
  exact DGAlgHom.IsQuasiIso.comp e.isQuasiIso hq_quot

private lemma cohomologyMap_mk_augmentation {R Ω : Type*} [CommRing R] [Ring Ω]
    [Algebra R Ω] {𝒜 : ℤ → Submodule R Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[R] Ω}
    {hΩ : IsDGAlgebra 𝒜 d} (ε : DGAlgAugmentation hΩ) (z : hΩ.cycles) :
    ε.cohomologyMap (Quotient.mk'' z : hΩ.Cohomology) =
      algEquivCohomologyOfZero (trivialGrading R R) (ε (z : Ω)) := by
  change ε.cohomologyMap (Ideal.Quotient.mk hΩ.boundaries.asIdeal z) = _
  rw [DGAlgHom.cohomologyMap_mk, algEquivCohomologyOfZero_apply]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (DGAlgHom.cyclesMap_apply_coe ε z))

end AbstractAugmentationHelpers

section ModuleLevel

variable (k : Type u) (A : Type v) [CommRing k] [NonUnitalRing A] [Module k A]

/-- The degreewise **word contracting homotopy**
`s_{A, n} : UniversalForms k A (n + 1) →ₗ[k] UniversalForms k A n`, sending each tensor word
`x da₀ da₁ ⋯ daₙ` to `x.fst • (0, a₀) da₁ ⋯ daₙ`. -/
noncomputable def contractWord (n : ℕ) :
    UniversalForms k A (n + 1) →ₗ[k] UniversalForms k A n :=
  TensorProduct.lift <|
    (LinearMap.lsmul k (UniversalForms k A n) ∘ₗ
      (LinearMap.fst k k A).comp (Unitization.linearEquiv k k A).toLinearMap).compl₂ <|
      TensorProduct.lift
        (TensorProduct.mk k (Unitization k A) (TensorPower k n A) ∘ₗ
          Unitization.inrHom k k A ∘ₗ (TauCeti.TensorPower.oneEquiv k A).toLinearMap) ∘ₗ
        TensorPower.splitAt k A (n + 1) 1 (Nat.le_add_left 1 n)

/-- Definitional equality for `UniversalForms.contractWord`. -/
theorem contractWord_def (n : ℕ) :
    contractWord k A n =
      TensorProduct.lift ((LinearMap.lsmul k (UniversalForms k A n) ∘ₗ
        (LinearMap.fst k k A).comp (Unitization.linearEquiv k k A).toLinearMap).compl₂
        (TensorProduct.lift (TensorProduct.mk k (Unitization k A) (TensorPower k n A) ∘ₗ
          Unitization.inrHom k k A ∘ₗ (TauCeti.TensorPower.oneEquiv k A).toLinearMap) ∘ₗ
          TensorPower.splitAt k A (n + 1) 1 (Nat.le_add_left 1 n))) := rfl

variable {k A}

/-- Evaluation of `contractWord` on a tensor word `word k A x a`. -/
@[simp, grind =]
theorem contractWord_word (n : ℕ) (x : Unitization k A) (a : Fin (n + 1) → A) :
    contractWord k A n (word k A x a) =
      x.fst • word k A (a 0 : Unitization k A) (Fin.tail a) := by
  rw [contractWord, word_def, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorPower.splitAt_tprod, TensorProduct.lift.tmul]
  simp only [LinearEquiv.coe_coe, Unitization.linearEquiv_apply, LinearMap.fst_apply,
    LinearMap.lsmul_apply, LinearMap.comp_apply, TauCeti.TensorPower.oneEquiv_tprod,
    Fin.castLE_zero, Unitization.inrHom_apply, TensorProduct.mk_apply, word_def]
  congr 3; funext j; exact congrArg a (Fin.ext (Nat.add_comm 1 j.1))

/-- Iterating `contractWord` twice vanishes identically (`s_{A, n} ∘ s_{A, n+1} = 0`). -/
@[simp]
theorem contractWord_contractWord (n : ℕ) (ω : UniversalForms k A (n + 2)) :
    contractWord k A n (contractWord k A (n + 1) ω) = 0 := by
  induction ω using induction_on k A with
  | hword x a =>
    rw [contractWord_word, map_smul, contractWord_word, Unitization.fst_inr, zero_smul, smul_zero]
  | hadd ω₁ ω₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

/-- In degree zero, `s_{A, 0}(d ω₀) = ω₀ - (zeroEquiv k A ω₀).fst • word k A 1 Fin.elim0`. -/
theorem contractWord_d_zero (ω₀ : UniversalForms k A 0) :
    contractWord k A 0 (d k A 0 ω₀) =
      ω₀ - (zeroEquiv k A ω₀).fst • word k A 1 Fin.elim0 := by
  induction ω₀ using induction_on k A with
  | hword x a =>
    obtain rfl : a = Fin.elim0 := Subsingleton.elim _ _
    rw [d_word, contractWord_word, Unitization.fst_one, one_smul, Fin.cons_zero, zeroEquiv_word]
    have htail : Fin.tail (Fin.cons (α := fun _ ↦ A) x.snd Fin.elim0) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [htail, word_eq_smul_one_add k A x Fin.elim0, add_sub_cancel_left]
  | hadd ω₁ ω₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add, Unitization.fst_add, add_smul]; abel

/-- Degreewise chain-homotopy identity in every positive degree `n + 1`:
`d n (s_{A, n} ω) + s_{A, n + 1} (d (n + 1) ω) = ω`. -/
theorem d_contractWord_add_contractWord_d (n : ℕ) (ω : UniversalForms k A (n + 1)) :
    d k A n (contractWord k A n ω) + contractWord k A (n + 1) (d k A (n + 1) ω) = ω := by
  induction ω using induction_on k A with
  | hword x a =>
    rw [contractWord_word, map_smul, d_word, Unitization.snd_inr, Fin.cons_self_tail,
      d_word, contractWord_word, Unitization.fst_one, one_smul, Fin.cons_zero, Fin.tail_cons,
      ← word_eq_smul_one_add]
  | hadd ω₁ ω₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, h₁, h₂]

variable (k A) in
/-- Exactness of `(UniversalForms k A •, d)` in every positive degree `n + 1`:
`ker(d : Ω^{n+1}(A) → Ω^{n+2}(A)) = range(d : Ω^n(A) → Ω^{n+1}(A))`. -/
theorem ker_d_succ_eq_range_d (n : ℕ) :
    LinearMap.ker (d k A (n + 1)) = LinearMap.range (d k A n) := by
  ext ω; rw [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hω ↦ ⟨contractWord k A n ω, ?_⟩, fun ⟨η, hη⟩ ↦ hη ▸ d_d k A n η⟩
  have h := d_contractWord_add_contractWord_d n ω
  rwa [hω, map_zero, add_zero] at h

variable (k A) in
/-- Kernel of `d : Ω^0(A) → Ω^1(A)`: the degree-zero cycles are precisely the `k`-span of the
forced unit `word k A 1 Fin.elim0`. -/
theorem ker_d_zero_eq_span_one :
    LinearMap.ker (d k A 0) = Submodule.span k {word k A 1 Fin.elim0} := by
  ext ω₀; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hω ↦ ⟨(zeroEquiv k A ω₀).fst, ?_⟩, ?_⟩
  · have h := contractWord_d_zero ω₀; rw [hω, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · rintro ⟨r, rfl⟩; rw [map_smul, d_word, Unitization.snd_one, word_cons_zero, smul_zero]

variable (k A) in
/-- The global **contracting homotopy**
`s_A : (⨁ n, UniversalForms k A n) →ₗ[k] (⨁ n, UniversalForms k A n)` of degree `-1`, vanishing on
degree `0` and acting on degree `n + 1` via `contractWord k A n`. -/
noncomputable def contractingHomotopy :
    (⨁ n, UniversalForms k A n) →ₗ[k] ⨁ n, UniversalForms k A n :=
  DirectSum.toModule k ℕ _ fun
    | 0 => 0
    | n + 1 => DirectSum.lof k ℕ (UniversalForms k A) n ∘ₗ contractWord k A n

/-- Definitional equality for `UniversalForms.contractingHomotopy`. -/
theorem contractingHomotopy_def :
    contractingHomotopy k A = DirectSum.toModule k ℕ _ (fun
      | 0 => 0
      | n + 1 => DirectSum.lof k ℕ (UniversalForms k A) n ∘ₗ contractWord k A n) := rfl

/-- `contractingHomotopy k A` vanishes on degree-zero forms. -/
@[simp, grind =]
theorem contractingHomotopy_of_zero (ω : UniversalForms k A 0) :
    contractingHomotopy k A (DirectSum.of _ 0 ω) = 0 := by
  rw [contractingHomotopy_def, toModule_of, LinearMap.zero_apply]

/-- On degree `n + 1`, `contractingHomotopy k A` places `contractWord k A n ω` in degree `n`. -/
@[simp, grind =]
theorem contractingHomotopy_of_succ (n : ℕ) (ω : UniversalForms k A (n + 1)) :
    contractingHomotopy k A (DirectSum.of _ (n + 1) ω) = DirectSum.of _ n (contractWord k A n ω) :=
  by rw [contractingHomotopy_def, toModule_of, LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- `contractingHomotopy k A` maps `grading k A p` into `grading k A (p - 1)` for all `p : ℤ`. -/
theorem contractingHomotopy_mem_grading {p : ℤ} {ξ : ⨁ n, UniversalForms k A n}
    (hξ : ξ ∈ grading k A p) :
    contractingHomotopy k A ξ ∈ grading k A (p - 1) := by
  rcases eq_of_mem_grading hξ with rfl | ⟨n, ω, rfl, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · rcases n with _ | m
    · rw [contractingHomotopy_of_zero]; exact zero_mem _
    · rw [contractingHomotopy_of_succ]
      exact (by omega : ((m + 1 : ℕ) : ℤ) - 1 = m) ▸ of_mem_grading (contractWord k A m ω)

/-- Square-zero law for `contractingHomotopy`: `s_A (s_A ξ) = 0` for all `ξ`. -/
@[simp]
theorem contractingHomotopy_contractingHomotopy (ξ : ⨁ n, UniversalForms k A n) :
    contractingHomotopy k A (contractingHomotopy k A ξ) = 0 := by
  induction ξ using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of m ω =>
    rcases m with _ | _ | m
    · rw [contractingHomotopy_of_zero, map_zero]
    · rw [contractingHomotopy_of_succ, contractingHomotopy_of_zero]
    · rw [contractingHomotopy_of_succ, contractingHomotopy_of_succ, contractWord_contractWord,
        map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end ModuleLevel

section AlgebraLevel

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- `contractingHomotopy k A` takes values in `ker (augmentation k A)`: `ε (s_A ξ) = 0`. -/
@[simp]
theorem augmentation_contractingHomotopy (ξ : ⨁ n, UniversalForms k A n) :
    augmentation k A (contractingHomotopy k A ξ) = 0 := by
  induction ξ using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of m ω =>
    rcases m with _ | _ | m
    · rw [contractingHomotopy_of_zero, map_zero]
    · rw [contractingHomotopy_of_succ]
      induction ω using induction_on k A with
      | hword x a =>
        rw [contractWord_word, DirectSum.of_smul, map_smul, augmentation_of_zero_word,
          Unitization.fst_inr, smul_zero]
      | hadd ω₁ ω₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
    · rw [contractingHomotopy_of_succ, augmentation_of_succ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- `contractingHomotopy k A` lands in `(augmentation k A).twoSidedIdeal`. -/
theorem contractingHomotopy_mem_augmentation_twoSidedIdeal (ξ : ⨁ n, UniversalForms k A n) :
    contractingHomotopy k A ξ ∈ (augmentation k A).twoSidedIdeal :=
  (augmentation k A).mem_twoSidedIdeal.mpr (augmentation_contractingHomotopy ξ)

/-- **Global Chain-Homotopy Identity for Universal Differential Forms**:
`d(s_A ξ) + s_A(d ξ) = ξ - ε_{Ω(A)}(ξ) • 1` for every `ξ : ⨁ n, UniversalForms k A n`. -/
theorem differential_contractingHomotopy_add_contractingHomotopy_differential
    (ξ : ⨁ n, UniversalForms k A n) :
    differential k A (contractingHomotopy k A ξ) +
        contractingHomotopy k A (differential k A ξ) =
      ξ - augmentation k A ξ • 1 := by
  induction ξ using DirectSum.induction_on with
  | zero => simp only [map_zero, add_zero, zero_smul]; abel
  | of m ω =>
    rcases m with _ | m
    · rw [contractingHomotopy_of_zero, map_zero, zero_add, differential_of,
        contractingHomotopy_of_succ, contractWord_d_zero, map_sub, DirectSum.of_smul,
        augmentation_of_zero, one_def]
    · rw [contractingHomotopy_of_succ, differential_of, differential_of,
        contractingHomotopy_of_succ, ← map_add, d_contractWord_add_contractWord_d,
        augmentation_of_succ, zero_smul]; abel
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, add_smul, add_add_add_comm, hx, hy]; abel

/-- `contractingHomotopy k A` vanishes on the multiplicative unit `1`. -/
@[simp]
theorem contractingHomotopy_one : contractingHomotopy k A (1 : ⨁ n, UniversalForms k A n) = 0 := by
  rw [one_def, contractingHomotopy_of_zero]

variable (k A) in
/-- **Acyclicity of the Augmentation Ideal**: every cycle in `(augmentation k A).twoSidedIdeal` is
the differential of an element in `(augmentation k A).twoSidedIdeal` (explicitly `s_A z`). -/
theorem isAcyclic_augmentation_twoSidedIdeal :
    IsDGIdeal.IsAcyclic (differential k A) (augmentation k A).twoSidedIdeal := by
  intro z hz hdz
  refine ⟨contractingHomotopy k A z, contractingHomotopy_mem_augmentation_twoSidedIdeal z, ?_⟩
  have h := differential_contractingHomotopy_add_contractingHomotopy_differential z
  rw [hdz, map_zero, add_zero, (augmentation k A).mem_twoSidedIdeal.mp hz, zero_smul] at h
  exact h.trans (by abel)

variable (k A) in
/-- The canonical scalar augmentation `augmentation k A` is a quasi-isomorphism of differential
graded `k`-algebras. -/
theorem isQuasiIso_augmentation : DGAlgHom.IsQuasiIso (augmentation k A) :=
  isQuasiIso_of_isAcyclic_augmentation (augmentation k A)
    (isAcyclic_augmentation_twoSidedIdeal k A)

variable (k A) in
/-- The canonical scalar augmentation `augmentation k A` is a trivial fibration (surjective
quasi-isomorphism) of differential graded `k`-algebras. -/
theorem isTrivialFibration_augmentation : DGAlgHom.IsTrivialFibration (augmentation k A) :=
  ⟨(augmentation k A).surjective, isQuasiIso_augmentation k A⟩

variable (k A) in
/-- The cohomology of `(⨁ n, UniversalForms k A n, differential k A)` vanishes in every nonzero
degree `p ≠ 0`. -/
theorem cohomologyGrading_eq_bot_of_ne_zero {p : ℤ} (hp : p ≠ 0) :
    (isDGAlgebra k A).cohomologyGrading p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro c hc
  apply (isQuasiIso_augmentation k A).1; rw [map_zero]
  have hmem : (augmentation k A).cohomologyMap c ∈
      (isDGAlgebra_trivialGrading k).cohomologyGrading p :=
    GradedFunLike.map_mem (augmentation k A).cohomologyMap hc
  rw [← map_algEquivCohomologyOfZero_eq_cohomologyGrading (trivialGrading k k) p,
    trivialGrading_eq_bot k k hp, Submodule.map_bot, Submodule.mem_bot] at hmem
  exact hmem

variable (k A) in
/-- **Canonical Cohomology Algebra Isomorphism**: the scalar augmentation `augmentation k A`
induces a canonical `k`-algebra isomorphism `H•(Ω•(A), d) ≃ₐ[k] k`. -/
noncomputable def cohomologyAlgEquiv : (isDGAlgebra k A).Cohomology ≃ₐ[k] k :=
  let hbij : Function.Bijective (augmentation k A).cohomologyMap.toAlgHom :=
    DGAlgHom.isQuasiIso_iff.mp (isQuasiIso_augmentation k A)
  (AlgEquiv.ofBijective (augmentation k A).cohomologyMap.toAlgHom hbij).trans
    (algEquivCohomologyOfZero (trivialGrading k k)).symm

/-- Intertwining of `cohomologyAlgEquiv k A` with `(augmentation k A).cohomologyMap`. -/
theorem algEquivCohomologyOfZero_cohomologyAlgEquiv (c : (isDGAlgebra k A).Cohomology) :
    algEquivCohomologyOfZero (trivialGrading k k) (cohomologyAlgEquiv k A c) =
      (augmentation k A).cohomologyMap c := by
  let hbij : Function.Bijective (augmentation k A).cohomologyMap.toAlgHom :=
    DGAlgHom.isQuasiIso_iff.mp (isQuasiIso_augmentation k A)
  change algEquivCohomologyOfZero (trivialGrading k k)
    ((algEquivCohomologyOfZero (trivialGrading k k)).symm
      (AlgEquiv.ofBijective (augmentation k A).cohomologyMap.toAlgHom hbij c)) =
    (augmentation k A).cohomologyMap c
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.ofBijective_apply, GradedAlgHom.coe_toAlgHom]

/-- On the cohomology class of a cycle `z`, `cohomologyAlgEquiv k A` evaluates to
`augmentation k A z`. -/
@[simp]
theorem cohomologyAlgEquiv_mk (z : (isDGAlgebra k A).cycles) :
    cohomologyAlgEquiv k A (Quotient.mk'' z : (isDGAlgebra k A).Cohomology) =
      augmentation k A (z : ⨁ n, UniversalForms k A n) := by
  apply (algEquivCohomologyOfZero (trivialGrading k k)).injective
  rw [algEquivCohomologyOfZero_cohomologyAlgEquiv]
  exact cohomologyMap_mk_augmentation (augmentation k A) z

/-- The inverse of `cohomologyAlgEquiv k A` maps `r : k` to
`algebraMap k (isDGAlgebra k A).Cohomology r`. -/
@[simp]
theorem cohomologyAlgEquiv_symm_apply (r : k) :
    (cohomologyAlgEquiv k A).symm r = algebraMap k (isDGAlgebra k A).Cohomology r :=
  AlgEquiv.commutes (cohomologyAlgEquiv k A).symm r

end AlgebraLevel

end ContractingHomotopy

/-! ### Nontriviality and separation witnesses -/

section Witnesses

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- Over any nontrivial commutative ring `k`, `1 d1 ⋯ d1 ≠ 0` in `UniversalForms k k n`. -/
theorem word_one_const_one_ne_zero (n : ℕ) :
    word k k (1 : Unitization k k) (fun _ : Fin n ↦ (1 : k)) ≠ 0 := fun h ↦ by
  have hlift := congrArg (liftComponent (LinearMap.id : k →ₗ[k] k) (NonUnitalAlgHom.id k k) n) h
  rw [map_zero, liftComponent_word, liftUnitization_one, _root_.one_mul, List.ofFn_const,
    List.prod_replicate, LinearMap.id_apply, NonUnitalAlgHom.coe_id, id_eq, one_pow] at hlift
  exact one_ne_zero hlift

/-- Over any nontrivial commutative ring `k`, `UniversalForms k k n` is nontrivial in every degree
`n : ℕ`. -/
theorem nontrivial_universalForms_self (n : ℕ) : Nontrivial (UniversalForms k k n) :=
  ⟨⟨word k k 1 (fun _ ↦ 1), 0, word_one_const_one_ne_zero k n⟩⟩

/-- Even when `A = k` is unital, `ι k k 1 ≠ 1` in `⨁ n, UniversalForms k k n`. -/
theorem ι_one_ne_one : ι k k (1 : k) ≠ (1 : ⨁ n, UniversalForms k k n) := fun h ↦ by
  have haug := congrArg (augmentation k k) h
  rw [augmentation_ι, augmentation_one] at haug; exact zero_ne_one haug

/-- Over any nontrivial commutative ring `k`, there exist distinct morphisms in
`DGAlgHom (isDGAlgebra k k) (isDGAlgebra_trivialGrading k)`. -/
theorem exists_ne_dgAlgHom_trivialGrading :
    ∃ Φ Ψ : DGAlgHom (isDGAlgebra k k) (isDGAlgebra_trivialGrading k), Φ ≠ Ψ :=
  ⟨augmentation k k, liftDGAlgHom (isDGAlgebra_trivialGrading k) (AlgHom.id k k).toNonUnitalAlgHom
    (fun _ ↦ (mem_trivialGrading_iff k k).mpr (Or.inl rfl)), fun h ↦ by
      have h1 := DFunLike.congr_fun h (ι k k 1)
      rw [augmentation_ι, liftDGAlgHom_ι] at h1; exact zero_ne_one h1⟩

end Witnesses

end TauCeti.UniversalForms
