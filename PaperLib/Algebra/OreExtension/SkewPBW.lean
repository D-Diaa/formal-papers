module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import TauCeti.Algebra.OreExtension.Basic

/-!
# Skew PBW Extensions and Structural Classes

This module defines skew PBW (Poincaré–Birkhoff–Witt) extensions, ordered PBW monomials,
the unique coordinate representation and degree-lexicographic leading exponent, the twisting
endomorphisms `σ_i` and `σ_i`-derivations `δ_i`, variable-commutation scalars `d_{i,j}`,
and the standard structural classes (`IsEndomorphismType`, `IsDerivationType`,
`IsSemiCommutative`, `IsQuasiCommutative`, `IsBijective`).

## Main declarations

- `SkewPBW.monomial`: ordered monomials in `Fin n → A` and multiplication identities.
- `SkewPBW.IsSkewPBWExtension`: coordinate extraction (`coords`, `exp`, `deg`),
  twisting maps (`sigma`, `delta`, `sigmaAlgHom`, `sigmaDerivation`), and commutation
  coefficients (`mulVarCoeff`, `mulVarR0`, `mulVarRk`).
- Structural predicates: `IsEndomorphismType`, `IsDerivationType`, `IsSemiCommutative`,
  `IsQuasiCommutative`, `IsBijective`.
-/

public section

namespace SkewPBW

/-! ### 1. Ordered PBW monomials -/

section Monomial

private lemma list_prod_ofFn_ite_eq {A : Type*} [Monoid A] {n : ℕ} (i : Fin n) (a : A) :
    (List.ofFn fun j : Fin n ↦ if j = i then a else 1).prod = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have h1 : (List.ofFn fun j : Fin n ↦ if j.succ = 0 then a else 1).prod = 1 :=
        List.prod_eq_one fun _ hx ↦ by rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h1, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i').symm, one_mul]
      simpa only [Fin.succ_inj] using ih i'

private lemma list_prod_ofFn_mul_split {A : Type*} [Monoid A] {n : ℕ} (u v : Fin n → A)
    (i : Fin n) (hu : ∀ j : Fin n, i < j → u j = 1) (hv : ∀ j : Fin n, j < i → v j = 1) :
    (List.ofFn fun j : Fin n ↦ u j * v j).prod = (List.ofFn u).prod * (List.ofFn v).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have ht : (List.ofFn fun j : Fin n ↦ u j.succ).prod = 1 := List.prod_eq_one fun _ hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; exact hu j.succ (Fin.succ_pos j)
      have huv : (List.ofFn fun j : Fin n ↦ u j.succ * v j.succ) =
          List.ofFn fun j : Fin n ↦ v j.succ :=
        List.ofFn_inj.mpr <| funext fun j ↦ by rw [hu j.succ (Fin.succ_pos j), one_mul]
      rw [ht, mul_one, huv, mul_assoc]
    · rw [hv 0 (Fin.succ_pos i'), mul_one, ih (fun j ↦ u j.succ) (fun j ↦ v j.succ) i'
        (fun j hj ↦ hu j.succ (Fin.succ_lt_succ_iff.mpr hj))
        (fun j hj ↦ hv j.succ (Fin.succ_lt_succ_iff.mpr hj)), mul_assoc, one_mul]

/-- The ordered monomial `x_0^{α_0} * x_1^{α_1} * ... * x_{n-1}^{α_{n-1}}`. -/
def monomial {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (α : Fin n →₀ ℕ) : A :=
  (List.ofFn fun i : Fin n ↦ x i ^ α i).prod

theorem monomial_def {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (α : Fin n →₀ ℕ) :
    monomial x α = (List.ofFn fun i : Fin n ↦ x i ^ α i).prod := by rfl

@[simp] theorem monomial_zero {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) :
    monomial x 0 = 1 := by
  rw [monomial_def]
  exact List.prod_eq_one fun _ hy ↦ by rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩; simp

@[simp] theorem monomial_single {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    (i : Fin n) (k : ℕ) : monomial x (Finsupp.single i k) = x i ^ k := by
  rw [monomial_def, show (fun j : Fin n ↦ x j ^ (Finsupp.single i k) j) = fun j : Fin n ↦
    if j = i then x i ^ k else 1 from funext fun j ↦ by by_cases hji : j = i <;> simp [hji]]
  exact list_prod_ofFn_ite_eq i (x i ^ k)

theorem monomial_single_one {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (i : Fin n) :
    monomial x (Finsupp.single i 1) = x i := by simp

theorem monomial_add_of_le {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α β : Fin n →₀ ℕ} (h : ∀ a b : Fin n, α a ≠ 0 → β b ≠ 0 → a ≤ b) :
    monomial x (α + β) = monomial x α * monomial x β := by
  classical
  by_cases hα : α = 0
  · subst hα; simp
  · have hne := Finsupp.support_nonempty_iff.mpr hα; let i := α.support.max' hne
    have hi : α i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
    rw [monomial_def, monomial_def, monomial_def, show (fun j : Fin n ↦ x j ^ (α + β) j) =
      fun j : Fin n ↦ x j ^ α j * x j ^ β j from funext fun j ↦ by rw [Finsupp.add_apply, pow_add]]
    refine list_prod_ofFn_mul_split _ _ i
      (fun j hj ↦ by rw [by_contra fun hnz ↦ absurd (Finset.le_max' _ j
        (Finsupp.mem_support_iff.mpr hnz)) (not_le_of_gt hj), pow_zero])
      (fun j hj ↦ by rw [by_contra fun hnz ↦ absurd (h i j hi hnz) (not_le_of_gt hj), pow_zero])

@[simp] theorem monomial_add_single_of_le {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α : Fin n →₀ ℕ} {i : Fin n} (h : ∀ j : Fin n, α j ≠ 0 → j ≤ i) (k : ℕ) :
    monomial x (α + Finsupp.single i k) = monomial x α * x i ^ k := by
  rw [monomial_add_of_le x, monomial_single]
  intro a b ha hb; rcases eq_or_ne b i with rfl | hbi
  · exact h a ha
  · simp [hbi] at hb

@[simp] theorem mul_monomial_of_le {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α : Fin n →₀ ℕ} {i : Fin n} (h : ∀ j : Fin n, α j ≠ 0 → i ≤ j) :
    x i * monomial x α = monomial x (Finsupp.single i 1 + α) := by
  rw [monomial_add_of_le x, monomial_single, pow_one]
  intro a b ha hb; rcases eq_or_ne a i with rfl | hai
  · exact h b hb
  · simp [hai] at ha

private lemma finsupp_split_min {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    let i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
    let α' := α - Finsupp.single i₀ 1
    α i₀ ≠ 0 ∧ Finsupp.single i₀ 1 + α' = α ∧ α'.degree + 1 = α.degree ∧
      (∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) ∧ monomial x α = x i₀ * monomial x α' := by
  have hne := Finsupp.support_nonempty_iff.mpr hα
  let i₀ := α.support.min' hne; let α' := α - Finsupp.single i₀ 1
  have hi₀ : α i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hα_eq : Finsupp.single i₀ 1 + α' = α := by
    ext m; by_cases hm : m = i₀ <;> simp [α', hm]; omega
  have hdeg : α'.degree + 1 = α.degree := by
    have hs : (Finsupp.single i₀ 1).degree + α'.degree = α.degree := by rw [← map_add, hα_eq]
    simp only [Finsupp.degree_single] at hs; omega
  have hle : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m := fun m hm ↦ by_contra fun hlt ↦
    hlt (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [α', h0] at hm))
  exact ⟨hi₀, hα_eq, hdeg, hle,
    by conv_lhs => rw [← hα_eq]; exact (mul_monomial_of_le x hle).symm⟩

end Monomial

/-! ### 2. Skew PBW extensions, coordinate extraction, and twisting maps -/

/-- A ring `A` is a skew PBW extension of `R` (via `ι : R →+* A`) in `n` generators `x`. -/
structure IsSkewPBWExtension {R A : Type*} [Ring R] [Ring A] (ι : R →+* A)
    (n : ℕ) (x : Fin n → A) : Prop where
  injective : Function.Injective ι
  notMem_range : ∀ i : Fin n, x i ∉ Set.range ι
  basis_unique : ∀ a : A, ∃! c : (Fin n →₀ ℕ) →₀ R, a = c.sum fun α r ↦ ι r * monomial x α
  mul_coeff : ∀ (i : Fin n) (r : R), r ≠ 0 → ∃ c b : R, c ≠ 0 ∧ x i * ι r = ι c * x i + ι b
  mul_var : ∀ i j : Fin n, ∃ d : R, d ≠ 0 ∧ ∃ (r0 : R) (rk : Fin n → R),
    x j * x i - ι d * (x i * x j) = ι r0 + ∑ k : Fin n, ι (rk k) * x k

namespace IsSkewPBWExtension

section Core

variable {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}

theorem nontrivial_of_pos (h : IsSkewPBWExtension ι n x) (hn : 0 < n) :
    Nontrivial A ∧ Nontrivial R := by
  have hntA : Nontrivial A :=
    nontrivial_iff.mpr ⟨x ⟨0, hn⟩, ι 0, fun heq ↦ h.notMem_range ⟨0, hn⟩ ⟨0, heq.symm⟩⟩
  refine ⟨hntA, nontrivial_iff.mpr ⟨1, 0, fun h10 ↦ ?_⟩⟩
  have : Nontrivial A := hntA; exact one_ne_zero (by rw [← map_one ι, h10, map_zero] : (1 : A) = 0)

theorem compRingEquiv {R' : Type*} [Ring R'] (h : IsSkewPBWExtension ι n x) (e : R' ≃+* R) :
    IsSkewPBWExtension (ι.comp e.toRingHom) n x where
  injective := h.injective.comp e.injective
  notMem_range i := fun ⟨r', hr'⟩ ↦ h.notMem_range i ⟨e r', hr'⟩
  basis_unique a := by
    obtain ⟨c, hc, huniq⟩ := h.basis_unique a
    refine ⟨c.mapRange e.symm (map_zero e.symm), ?_, fun c' hc' ↦ ?_⟩
    · dsimp only; rw [hc, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      exact Finsupp.sum_congr fun _ _ ↦ by simp
    · have hm := huniq (c'.mapRange e (map_zero e))
        (by dsimp only; rw [hc', Finsupp.sum_mapRange_index (fun _ ↦ by simp)]; rfl)
      ext α; simpa using congrArg e.symm (congrArg (fun f ↦ f α) hm)
  mul_coeff i r' hr' := by
    obtain ⟨c, b, hc, hm⟩ := h.mul_coeff i (e r') fun h0 ↦ hr' (e.injective (by simp [h0]))
    exact ⟨e.symm c, e.symm b, fun h0 ↦ hc (e.symm.injective (by simp [h0])),
      by simpa [RingHom.comp_apply] using hm⟩
  mul_var i j := by
    obtain ⟨d, hd, r0, rk, hr⟩ := h.mul_var i j
    exact ⟨e.symm d, fun h0 ↦ hd (e.symm.injective (by simp [h0])),
      e.symm r0, fun k ↦ e.symm (rk k), by simpa [RingHom.comp_apply] using hr⟩

/-- The unique `R`-coordinate expansion of `a : A` in the ordered PBW basis `monomial x α`. -/
noncomputable def coords (h : IsSkewPBWExtension ι n x) (a : A) : (Fin n →₀ ℕ) →₀ R :=
  Classical.choose (h.basis_unique a).exists

theorem coords_def (h : IsSkewPBWExtension ι n x) (a : A) :
    h.coords a = Classical.choose (h.basis_unique a).exists := by rfl

theorem coords_spec (h : IsSkewPBWExtension ι n x) (a : A) :
    a = (h.coords a).sum fun α r ↦ ι r * monomial x α :=
  Classical.choose_spec (h.basis_unique a).exists

theorem coords_unique (h : IsSkewPBWExtension ι n x) {a : A} {c : (Fin n →₀ ℕ) →₀ R}
    (hc : a = c.sum fun α r ↦ ι r * monomial x α) : c = h.coords a :=
  (h.basis_unique a).unique hc (h.coords_spec a)

theorem coords_eq_iff (h : IsSkewPBWExtension ι n x) {a b : A} : h.coords a = h.coords b ↔ a = b :=
  ⟨fun hab ↦ by rw [h.coords_spec a, h.coords_spec b, hab], fun hab ↦ by rw [hab]⟩

@[simp] theorem coords_zero (h : IsSkewPBWExtension ι n x) : h.coords 0 = 0 :=
  (h.coords_unique (by simp)).symm

@[simp] theorem coords_add (h : IsSkewPBWExtension ι n x) (a b : A) :
    h.coords (a + b) = h.coords a + h.coords b :=
  (h.coords_unique (by rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [add_mul]), ← h.coords_spec a, ← h.coords_spec b])).symm

@[simp] theorem coords_neg (h : IsSkewPBWExtension ι n x) (a : A) : h.coords (-a) = -h.coords a :=
  by rw [← add_eq_zero_iff_eq_neg, ← h.coords_add, neg_add_cancel, h.coords_zero]

@[simp] theorem coords_sub (h : IsSkewPBWExtension ι n x) (a b : A) :
    h.coords (a - b) = h.coords a - h.coords b := by
  rw [sub_eq_add_neg, h.coords_add, h.coords_neg, ← sub_eq_add_neg]

@[simp] theorem coords_finset_sum {κ : Type*} (h : IsSkewPBWExtension ι n x) (s : Finset κ)
    (f : κ → A) : h.coords (∑ k ∈ s, f k) = ∑ k ∈ s, h.coords (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, h.coords_add, ih]

@[simp] theorem coords_ι_mul (h : IsSkewPBWExtension ι n x) (r : R) (a : A) :
    h.coords (ι r * a) = r • h.coords a := by
  symm; refine h.coords_unique ?_; conv_lhs => rw [h.coords_spec a, Finsupp.mul_sum]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun _ _ ↦ by simp [smul_eq_mul, map_mul, mul_assoc]

@[simp] theorem coords_monomial (h : IsSkewPBWExtension ι n x) (α : Fin n →₀ ℕ) :
    h.coords (monomial x α) = Finsupp.single α 1 :=
  (h.coords_unique (by rw [Finsupp.sum_single_index (by simp), map_one, one_mul])).symm

theorem coords_ι_mul_monomial (h : IsSkewPBWExtension ι n x) (r : R) (α : Fin n →₀ ℕ) :
    h.coords (ι r * monomial x α) = Finsupp.single α r := by
  rw [h.coords_ι_mul, h.coords_monomial, Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp] theorem coords_ι (h : IsSkewPBWExtension ι n x) (r : R) :
    h.coords (ι r) = Finsupp.single 0 r := by simpa using h.coords_ι_mul_monomial r 0

@[simp] theorem coords_var (h : IsSkewPBWExtension ι n x) (i : Fin n) :
    h.coords (x i) = Finsupp.single (Finsupp.single i 1) 1 := by
  simpa using h.coords_monomial (Finsupp.single i 1)

/-- The leading exponent of `a : A` with respect to the degree-lexicographic monomial order. -/
noncomputable def exp (h : IsSkewPBWExtension ι n x) (a : A) : Fin n →₀ ℕ :=
  MonomialOrder.degLex.toSyn.symm ((h.coords a).support.sup MonomialOrder.degLex.toSyn)

theorem exp_def (h : IsSkewPBWExtension ι n x) (a : A) : h.exp a =
    MonomialOrder.degLex.toSyn.symm ((h.coords a).support.sup MonomialOrder.degLex.toSyn) := by rfl

@[simp] theorem exp_zero (h : IsSkewPBWExtension ι n x) : h.exp 0 = 0 := by simp [exp_def]

/-- The total degree of `a : A` in the generators `x_0, ..., x_{n-1}`. -/
noncomputable def deg (h : IsSkewPBWExtension ι n x) (a : A) : ℕ :=
  (h.coords a).support.sup Finsupp.degree

theorem deg_def (h : IsSkewPBWExtension ι n x) (a : A) :
    h.deg a = (h.coords a).support.sup Finsupp.degree := by rfl

@[simp] theorem deg_zero (h : IsSkewPBWExtension ι n x) : h.deg 0 = 0 := by simp [deg_def]

theorem deg_eq_degree_exp (h : IsSkewPBWExtension ι n x) (a : A) : h.deg a = (h.exp a).degree := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (h.coords a).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
      ha (by rw [← h.coords_eq_iff, h0, h.coords_zero])
    obtain ⟨α, hα, hsup⟩ :=
      Finset.exists_mem_eq_sup (h.coords a).support hne MonomialOrder.degLex.toSyn
    have hexp : h.exp a ∈ (h.coords a).support := by
      rw [exp_def, hsup, AddEquiv.symm_apply_apply]; exact hα
    refine le_antisymm ?_ (by rw [deg_def]; exact Finset.le_sup hexp)
    rw [deg_def, Finset.sup_le_iff]; intro β hβ
    have hle : MonomialOrder.degLex.toSyn β ≤ MonomialOrder.degLex.toSyn (h.exp a) := by
      rw [exp_def, AddEquiv.apply_symm_apply]
      exact Finset.le_sup (f := MonomialOrder.degLex.toSyn) hβ
    exact Finsupp.DegLex.monotone_degree hle

theorem deg_add_le (h : IsSkewPBWExtension ι n x) (a b : A) :
    h.deg (a + b) ≤ max (h.deg a) (h.deg b) := by
  classical
  rw [deg_def, deg_def, deg_def, Finset.sup_le_iff]; intro α hα; rw [h.coords_add] at hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with ha | hb
  · exact (Finset.le_sup ha).trans (le_max_left _ _)
  · exact (Finset.le_sup hb).trans (le_max_right _ _)

@[simp] theorem deg_ι (h : IsSkewPBWExtension ι n x) (r : R) : h.deg (ι r) = 0 := by
  rw [deg_def, h.coords_ι]; by_cases hr : r = 0 <;> simp [Finsupp.support_single, hr]

private lemma mul_coeff_unique_coords (h : IsSkewPBWExtension ι n x) (i : Fin n) {r c b : R}
    (hcb : x i * ι r = ι c * x i + ι b) :
    c = h.coords (x i * ι r) (Finsupp.single i 1) ∧ b = h.coords (x i * ι r) 0 := by
  have hc : h.coords (x i * ι r) =
      Finsupp.single (Finsupp.single i 1) c + Finsupp.single 0 b := (h.coords_unique (by
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      monomial_single_one, monomial_zero, mul_one, hcb])).symm
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun h0 ↦ by
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0; simp at hi
  rw [hc]; simp [hne, hne.symm]

private lemma mul_ι_eq_coords (h : IsSkewPBWExtension ι n x) (i : Fin n) (r : R) : x i * ι r =
    ι (h.coords (x i * ι r) (Finsupp.single i 1)) * x i + ι (h.coords (x i * ι r) 0) := by
  by_cases hr : r = 0
  · subst hr; simp
  · obtain ⟨_, _, _, hcb⟩ := h.mul_coeff i r hr
    obtain ⟨rfl, rfl⟩ := h.mul_coeff_unique_coords i hcb; exact hcb

/-- The injective twisting ring endomorphism `σ_i : R →+* R`. -/
noncomputable def sigma (h : IsSkewPBWExtension ι n x) (i : Fin n) : R →+* R where
  toFun r := h.coords (x i * ι r) (Finsupp.single i 1)
  map_zero' := by simp
  map_one' := ((h.mul_coeff_unique_coords i (by simp : x i * ι 1 = ι 1 * x i + ι 0)).1).symm
  map_add' _ _ := by simp [mul_add]
  map_mul' r s := by
    have hmul : x i * ι (r * s) =
        ι (h.coords (x i * ι r) (Finsupp.single i 1) *
          h.coords (x i * ι s) (Finsupp.single i 1)) * x i +
        ι (h.coords (x i * ι r) (Finsupp.single i 1) * h.coords (x i * ι s) 0 +
          h.coords (x i * ι r) 0 * s) := by
      conv_lhs => rw [map_mul, ← mul_assoc, h.mul_ι_eq_coords i r, add_mul, mul_assoc,
        h.mul_ι_eq_coords i s, mul_add, ← mul_assoc]
      simp only [← map_mul, map_add, add_assoc]
    exact ((h.mul_coeff_unique_coords i hmul).1).symm

/-- The `σ_i`-derivation `δ_i : R →+ R`. -/
noncomputable def delta (h : IsSkewPBWExtension ι n x) (i : Fin n) : R →+ R where
  toFun r := h.coords (x i * ι r) 0
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

theorem sigma_apply (h : IsSkewPBWExtension ι n x) (i : Fin n) (r : R) :
    h.sigma i r = h.coords (x i * ι r) (Finsupp.single i 1) := by rfl

theorem delta_apply (h : IsSkewPBWExtension ι n x) (i : Fin n) (r : R) :
    h.delta i r = h.coords (x i * ι r) 0 := by rfl

theorem mul_ι_eq (h : IsSkewPBWExtension ι n x) (i : Fin n) (r : R) :
    x i * ι r = ι (h.sigma i r) * x i + ι (h.delta i r) := h.mul_ι_eq_coords i r

theorem mul_coeff_unique (h : IsSkewPBWExtension ι n x) (i : Fin n) {r c b : R}
    (hcb : x i * ι r = ι c * x i + ι b) : c = h.sigma i r ∧ b = h.delta i r :=
  h.mul_coeff_unique_coords i hcb

theorem sigma_injective (h : IsSkewPBWExtension ι n x) (i : Fin n) :
    Function.Injective (h.sigma i) := by
  refine (injective_iff_map_eq_zero (h.sigma i)).mpr fun r hr ↦ ?_; by_contra hr0
  obtain ⟨_, _, hc, hcb⟩ := h.mul_coeff i r hr0
  have heq := (h.mul_coeff_unique i hcb).1; rw [hr] at heq; exact hc heq

@[simp] theorem delta_one (h : IsSkewPBWExtension ι n x) (i : Fin n) : h.delta i 1 = 0 :=
  ((h.mul_coeff_unique i (by simp : x i * ι 1 = ι 1 * x i + ι 0)).2).symm

theorem delta_mul (h : IsSkewPBWExtension ι n x) (i : Fin n) (a b : R) :
    h.delta i (a * b) = h.sigma i a * h.delta i b + h.delta i a * b := by
  have hmul : x i * ι (a * b) = ι (h.sigma i a * h.sigma i b) * x i +
      ι (h.sigma i a * h.delta i b + h.delta i a * b) := by
    conv_lhs => rw [map_mul, ← mul_assoc, h.mul_ι_eq i a, add_mul, mul_assoc, h.mul_ι_eq i b,
      mul_add, ← mul_assoc]
    simp only [← map_mul, map_add, add_assoc]
  exact ((h.mul_coeff_unique i hmul).2).symm

/-- Predicate expressing that `d : R` is a valid commutation scalar `d_{i,j}` for `(x_j, x_i)`. -/
def IsMulVarCoeff (_h : IsSkewPBWExtension ι n x) (i j : Fin n) (d : R) : Prop :=
  d ≠ 0 ∧ ∃ (r0 : R) (rk : Fin n → R),
    x j * x i - ι d * (x i * x j) = ι r0 + ∑ k : Fin n, ι (rk k) * x k

theorem isMulVarCoeff_def (h : IsSkewPBWExtension ι n x) (i j : Fin n) (d : R) :
    h.IsMulVarCoeff i j d = (d ≠ 0 ∧ ∃ (r0 : R) (rk : Fin n → R),
      x j * x i - ι d * (x i * x j) = ι r0 + ∑ k : Fin n, ι (rk k) * x k) := by rfl

/-- Chosen variable commutation scalar `d_{i,j} : R` (`d_{i,j} ≠ 0`). -/
noncomputable def mulVarCoeff (h : IsSkewPBWExtension ι n x) (i j : Fin n) : R :=
  Classical.choose (h.mul_var i j)

theorem mulVarCoeff_def (h : IsSkewPBWExtension ι n x) (i j : Fin n) :
    h.mulVarCoeff i j = Classical.choose (h.mul_var i j) := by rfl

theorem mulVarCoeff_spec (h : IsSkewPBWExtension ι n x) (i j : Fin n) :
    h.IsMulVarCoeff i j (h.mulVarCoeff i j) := Classical.choose_spec (h.mul_var i j)

theorem mulVarCoeff_ne_zero (h : IsSkewPBWExtension ι n x) (i j : Fin n) :
    h.mulVarCoeff i j ≠ 0 := (h.mulVarCoeff_spec i j).1

/-- Chosen constant-term remainder `r_0^{(i,j)}` in the commutation relation for `(x_j, x_i)`. -/
noncomputable def mulVarR0 (h : IsSkewPBWExtension ι n x) (i j : Fin n) : R :=
  Classical.choose (h.mulVarCoeff_spec i j).2

/-- Chosen linear-term coefficients `r_k^{(i,j)}` in the commutation relation for `(x_j, x_i)`. -/
noncomputable def mulVarRk (h : IsSkewPBWExtension ι n x) (i j : Fin n) : Fin n → R :=
  Classical.choose (Classical.choose_spec (h.mulVarCoeff_spec i j).2)

theorem mul_var_eq (h : IsSkewPBWExtension ι n x) (i j : Fin n) :
    x j * x i - ι (h.mulVarCoeff i j) * (x i * x j) =
      ι (h.mulVarR0 i j) + ∑ k : Fin n, ι (h.mulVarRk i j k) * x k :=
  Classical.choose_spec (Classical.choose_spec (h.mulVarCoeff_spec i j).2)

private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]

private lemma eq_zero_of_mul_ordered_eq (h : IsSkewPBWExtension ι n x) {i j : Fin n}
    (hij : i ≤ j) {c r0 : R} {rk : Fin n → R}
    (heq : ι c * (x i * x j) = ι r0 + ∑ k : Fin n, ι (rk k) * x k) : c = 0 := by
  have h0 : Finsupp.single i 1 + Finsupp.single j 1 ≠ (0 : Fin n →₀ ℕ) := fun h0 ↦ by
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0; simp at hi
  have h1 (k : Fin n) : Finsupp.single i 1 + Finsupp.single j 1 ≠ Finsupp.single k 1 :=
    fun h1 ↦ by have hd := congrArg Finsupp.degree h1; simp at hd
  have hord : x i * x j = monomial x (Finsupp.single i 1 + Finsupp.single j 1) := by
    conv_lhs => rw [← monomial_single_one x j]
    exact mul_monomial_of_le x fun k hk ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · exact hij
      · simp [hkj] at hk
  rw [hord] at heq
  have hc := congrArg (fun a ↦ h.coords a (Finsupp.single i 1 + Finsupp.single j 1)) heq
  rw [h.coords_ι_mul_monomial, Finsupp.single_eq_same, h.coords_add, h.coords_ι,
    h.coords_finset_sum, Finsupp.add_apply, finsupp_finset_sum_apply,
    Finsupp.single_eq_of_ne h0, zero_add] at hc
  exact hc.trans (Finset.sum_eq_zero fun k _ ↦ by
    rw [← monomial_single_one x k, h.coords_ι_mul_monomial, Finsupp.single_eq_of_ne (h1 k)])

theorem eq_mulVarCoeff_of_le (h : IsSkewPBWExtension ι n x) {i j : Fin n} (hij : i ≤ j)
    {d r0 : R} {rk : Fin n → R}
    (hrel : x j * x i - ι d * (x i * x j) = ι r0 + ∑ k : Fin n, ι (rk k) * x k) :
    d = h.mulVarCoeff i j := by
  have hd : ι (h.mulVarCoeff i j - d) * (x i * x j) =
      ι (r0 - h.mulVarR0 i j) + ∑ k : Fin n, ι (rk k - h.mulVarRk i j k) * x k := by
    calc ι (h.mulVarCoeff i j - d) * (x i * x j)
        = (x j * x i - ι d * (x i * x j)) -
          (x j * x i - ι (h.mulVarCoeff i j) * (x i * x j)) := by rw [map_sub, sub_mul]; abel
      _ = ι (r0 - h.mulVarR0 i j) + ∑ k : Fin n, ι (rk k - h.mulVarRk i j k) * x k := by
            rw [hrel, h.mul_var_eq i j]; simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; abel
  exact (sub_eq_zero.mp (h.eq_zero_of_mul_ordered_eq hij hd)).symm

@[simp] theorem mulVarCoeff_diag (h : IsSkewPBWExtension ι n x) (i : Fin n) :
    h.mulVarCoeff i i = 1 :=
  (h.eq_mulVarCoeff_of_le le_rfl (r0 := 0) (rk := fun _ ↦ 0) (by simp)).symm

theorem mul_eq_one_of_isMulVarCoeff_of_lt (h : IsSkewPBWExtension ι n x) {i j : Fin n}
    (hij : i < j) {d₁ d₂ : R} (hd₁ : h.IsMulVarCoeff i j d₁) (hd₂ : h.IsMulVarCoeff j i d₂) :
    d₂ * d₁ = 1 := by
  rcases hd₁ with ⟨_, r0₁, rk₁, hrel₁⟩; rcases hd₂ with ⟨_, r0₂, rk₂, hrel₂⟩
  have hcomb : ι (1 - d₂ * d₁) * (x i * x j) =
      ι (r0₂ + d₂ * r0₁) + ∑ k : Fin n, ι (rk₂ k + d₂ * rk₁ k) * x k := by
    calc ι (1 - d₂ * d₁) * (x i * x j)
        = (x i * x j - ι d₂ * (x j * x i)) + ι d₂ * (ι r0₁ + ∑ k : Fin n, ι (rk₁ k) * x k) := by
            rw [map_sub, map_one, map_mul, sub_mul, one_mul, mul_assoc,
              sub_eq_iff_eq_add'.mp hrel₁, mul_add]; abel
      _ = ι (r0₂ + d₂ * r0₁) + ∑ k : Fin n, ι (rk₂ k + d₂ * rk₁ k) * x k := by
            rw [hrel₂]; simp only [mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul, map_add,
              add_mul, Finset.sum_add_distrib]; abel
  exact (sub_eq_zero.mp (h.eq_zero_of_mul_ordered_eq hij.le hcomb)).symm

theorem mulVarCoeff_mul_eq_one_of_lt (h : IsSkewPBWExtension ι n x) {i j : Fin n} (hij : i < j) :
    h.mulVarCoeff j i * h.mulVarCoeff i j = 1 :=
  h.mul_eq_one_of_isMulVarCoeff_of_lt hij (h.mulVarCoeff_spec i j) (h.mulVarCoeff_spec j i)

theorem eq_mulVarCoeff_of_isDedekindFinite [IsDedekindFiniteMonoid R]
    (h : IsSkewPBWExtension ι n x) {i j : Fin n} {d : R} (hd : h.IsMulVarCoeff i j d) :
    d = h.mulVarCoeff i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨_, _, _, hrel⟩ := hd; exact h.eq_mulVarCoeff_of_le hij.le hrel
  · obtain ⟨_, _, _, hrel⟩ := hd; exact h.eq_mulVarCoeff_of_le le_rfl hrel
  · have h1 := h.mul_eq_one_of_isMulVarCoeff_of_lt hji (h.mulVarCoeff_spec j i) hd
    have hu := mul_eq_one_symm (h.mulVarCoeff_mul_eq_one_of_lt hji)
    calc d = d * (h.mulVarCoeff j i * h.mulVarCoeff i j) := by rw [hu, mul_one]
      _ = h.mulVarCoeff i j := by rw [← mul_assoc, h1, one_mul]

theorem mulVarCoeff_unique [NoZeroDivisors R] (h : IsSkewPBWExtension ι n x) {i j : Fin n}
    {d : R} (hd : h.IsMulVarCoeff i j d) : d = h.mulVarCoeff i j :=
  h.eq_mulVarCoeff_of_isDedekindFinite hd

theorem isUnit_of_isMulVarCoeff [IsDedekindFiniteMonoid R] (h : IsSkewPBWExtension ι n x)
    {i j : Fin n} {d : R} (hd : h.IsMulVarCoeff i j d) : IsUnit d := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact IsUnit.of_mul_eq_one_right _
      (h.mul_eq_one_of_isMulVarCoeff_of_lt hij hd (h.mulVarCoeff_spec j i))
  · obtain ⟨_, _, _, hrel⟩ := hd
    rw [h.eq_mulVarCoeff_of_le le_rfl hrel, h.mulVarCoeff_diag]; exact isUnit_one
  · exact IsUnit.of_mul_eq_one _
      (h.mul_eq_one_of_isMulVarCoeff_of_lt hji (h.mulVarCoeff_spec j i) hd)

end Core

section AlgebraPromotion

variable {k R A : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  {ιₐ : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}

private lemma sigma_commutes (h : IsSkewPBWExtension ιₐ.toRingHom n x) (i : Fin n) (t : k) :
    h.sigma i (algebraMap k R t) = algebraMap k R t :=
  ((h.mul_coeff_unique i (by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Algebra.commutes, map_zero, add_zero] : x i * ιₐ.toRingHom (algebraMap k R t) =
      ιₐ.toRingHom (algebraMap k R t) * x i + ιₐ.toRingHom 0)).1).symm

/-- Promotion of `sigma i` to a `k`-algebra endomorphism `R →ₐ[k] R`. -/
noncomputable def sigmaAlgHom (h : IsSkewPBWExtension ιₐ.toRingHom n x) (i : Fin n) :
    R →ₐ[k] R where
  __ := h.sigma i
  commutes' t := h.sigma_commutes i t

@[simp] theorem sigmaAlgHom_apply (h : IsSkewPBWExtension ιₐ.toRingHom n x) (i : Fin n) (r : R) :
    h.sigmaAlgHom i r = h.sigma i r := by rfl

theorem sigmaAlgHom_injective (h : IsSkewPBWExtension ιₐ.toRingHom n x) (i : Fin n) :
    Function.Injective (h.sigmaAlgHom i) := h.sigma_injective i

/-- Promotion of `delta i` to a `TauCeti.SigmaDerivation (h.sigmaAlgHom i)`. -/
noncomputable def sigmaDerivation (h : IsSkewPBWExtension ιₐ.toRingHom n x) (i : Fin n) :
    TauCeti.SigmaDerivation (h.sigmaAlgHom i) where
  toFun := h.delta i
  map_add' := (h.delta i).map_add
  map_smul' t r := by
    have hda : h.delta i (algebraMap k R t) = 0 := ((h.mul_coeff_unique i (by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Algebra.commutes,
        map_zero, add_zero] : x i * ιₐ.toRingHom (algebraMap k R t) =
        ιₐ.toRingHom (algebraMap k R t) * x i + ιₐ.toRingHom 0)).2).symm
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, h.delta_mul, h.sigma_commutes, hda,
      zero_mul, add_zero]
  leibniz' := h.delta_mul i
  map_one' := h.delta_one i

@[simp] theorem sigmaDerivation_apply (h : IsSkewPBWExtension ιₐ.toRingHom n x)
    (i : Fin n) (r : R) : h.sigmaDerivation i r = h.delta i r := by rfl

end AlgebraPromotion

/-! ### 3. Classes of skew PBW extensions and iterated Ore embeddings -/

section Classes

variable {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}

/-- A skew PBW extension is of endomorphism type if every twisting derivation `δ_i` vanishes. -/
def IsEndomorphismType (h : IsSkewPBWExtension ι n x) : Prop := ∀ i : Fin n, h.delta i = 0

theorem isEndomorphismType_def (h : IsSkewPBWExtension ι n x) :
    h.IsEndomorphismType = (∀ i : Fin n, h.delta i = 0) := by rfl

theorem isEndomorphismType_iff (h : IsSkewPBWExtension ι n x) :
    h.IsEndomorphismType ↔ ∀ (i : Fin n) (r : R), x i * ι r = ι (h.sigma i r) * x i :=
  ⟨fun he i r ↦ by rw [h.mul_ι_eq i r, he i, AddMonoidHom.zero_apply, map_zero, add_zero],
   fun hr i ↦ AddMonoidHom.ext fun r ↦ ((h.mul_coeff_unique i (by simpa using hr i r)).2).symm⟩

/-- A skew PBW extension is of derivation type if every twisting endomorphism `σ_i` is `id`. -/
def IsDerivationType (h : IsSkewPBWExtension ι n x) : Prop := ∀ i : Fin n, h.sigma i = RingHom.id R

theorem isDerivationType_def (h : IsSkewPBWExtension ι n x) :
    h.IsDerivationType = (∀ i : Fin n, h.sigma i = RingHom.id R) := by rfl

theorem isDerivationType_iff (h : IsSkewPBWExtension ι n x) :
    h.IsDerivationType ↔ ∀ (i : Fin n) (r : R), x i * ι r = ι r * x i + ι (h.delta i r) :=
  ⟨fun hd i r ↦ by rw [h.mul_ι_eq i r, hd i, RingHom.id_apply],
   fun hr i ↦ RingHom.ext fun r ↦ ((h.mul_coeff_unique i (hr i r)).1).symm⟩

/-- A skew PBW extension is semi-commutative if all variables skew-commute modulo `R \ {0}`. -/
def IsSemiCommutative (_h : IsSkewPBWExtension ι n x) : Prop :=
  ∀ i j : Fin n, ∃ d : R, d ≠ 0 ∧ x j * x i = ι d * (x i * x j)

theorem isSemiCommutative_def (h : IsSkewPBWExtension ι n x) : h.IsSemiCommutative =
    (∀ i j : Fin n, ∃ d : R, d ≠ 0 ∧ x j * x i = ι d * (x i * x j)) := by rfl

theorem IsSemiCommutative.mul_var_eq {h : IsSkewPBWExtension ι n x} (hs : h.IsSemiCommutative)
    (i j : Fin n) : x j * x i = ι (h.mulVarCoeff i j) * (x i * x j) := by
  rcases le_or_gt i j with hij | hji
  · obtain ⟨d, _, hd⟩ := hs i j
    rwa [← h.eq_mulVarCoeff_of_le hij (r0 := 0) (rk := fun _ ↦ 0) (by simpa [sub_eq_zero] using hd)]
  · obtain ⟨d', _, hd'⟩ := hs j i; have hrel := h.mul_var_eq i j
    have hc : ι (1 - h.mulVarCoeff i j * d') * (x j * x i) =
        ι (h.mulVarR0 i j) + ∑ k : Fin n, ι (h.mulVarRk i j k) * x k := by
      rw [map_sub, map_one, map_mul, sub_mul, one_mul, mul_assoc, ← hd', hrel]
    rw [h.eq_zero_of_mul_ordered_eq hji.le hc, map_zero, zero_mul] at hc
    exact sub_eq_zero.mp (hrel.trans hc.symm)

theorem isSemiCommutative_iff (h : IsSkewPBWExtension ι n x) :
    h.IsSemiCommutative ↔ ∀ i j : Fin n, x j * x i = ι (h.mulVarCoeff i j) * (x i * x j) :=
  ⟨fun hs i j ↦ hs.mul_var_eq i j,
   fun hr i j ↦ ⟨h.mulVarCoeff i j, h.mulVarCoeff_ne_zero i j, hr i j⟩⟩

/-- A skew PBW extension is quasi-commutative if it is both of endomorphism type and
semi-commutative. -/
def IsQuasiCommutative (h : IsSkewPBWExtension ι n x) : Prop :=
  h.IsEndomorphismType ∧ h.IsSemiCommutative

theorem isQuasiCommutative_def (h : IsSkewPBWExtension ι n x) :
    h.IsQuasiCommutative = (h.IsEndomorphismType ∧ h.IsSemiCommutative) := by rfl

theorem IsQuasiCommutative.mul_var_eq {h : IsSkewPBWExtension ι n x}
    (hq : h.IsQuasiCommutative) (i j : Fin n) :
    x j * x i = ι (h.mulVarCoeff i j) * (x i * x j) := hq.2.mul_var_eq i j

theorem IsQuasiCommutative.isUnit_mulVarCoeff [IsDedekindFiniteMonoid R]
    {h : IsSkewPBWExtension ι n x} (_hq : h.IsQuasiCommutative) (i j : Fin n) :
    IsUnit (h.mulVarCoeff i j) := h.isUnit_of_isMulVarCoeff (h.mulVarCoeff_spec i j)

theorem isQuasiCommutative_iff (h : IsSkewPBWExtension ι n x) : h.IsQuasiCommutative ↔
    (∀ (i : Fin n) (r : R), x i * ι r = ι (h.sigma i r) * x i) ∧
      (∀ i j : Fin n, ∃ d : R, d ≠ 0 ∧ x j * x i = ι d * (x i * x j)) := by
  rw [isQuasiCommutative_def, h.isEndomorphismType_iff, h.isSemiCommutative_def]

/-- A skew PBW extension is bijective if every `σ_i` is bijective and every upper scalar
`d_{i,j}` (`i < j`) is a unit. -/
def IsBijective (h : IsSkewPBWExtension ι n x) : Prop :=
  (∀ i : Fin n, Function.Bijective (h.sigma i)) ∧
    (∀ i j : Fin n, i < j → IsUnit (h.mulVarCoeff i j))

theorem isBijective_def (h : IsSkewPBWExtension ι n x) : h.IsBijective =
    ((∀ i : Fin n, Function.Bijective (h.sigma i)) ∧
      (∀ i j : Fin n, i < j → IsUnit (h.mulVarCoeff i j))) := by rfl

theorem isBijective_iff_of_isDedekindFinite [IsDedekindFiniteMonoid R]
    (h : IsSkewPBWExtension ι n x) : h.IsBijective ↔ ∀ i : Fin n, Function.Bijective (h.sigma i) :=
  ⟨fun hb ↦ hb.1, fun hb ↦ ⟨hb, fun i j _ ↦ h.isUnit_of_isMulVarCoeff (h.mulVarCoeff_spec i j)⟩⟩

end Classes

end IsSkewPBWExtension

end SkewPBW
