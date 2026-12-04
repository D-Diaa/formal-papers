module

public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Ring

/-!
# Euclidean Functions, Multiplicative Normalization, and Motzkin's Minimal Euclidean Function

This module develops the general theory of $\mathbb{N}$-valued Euclidean functions on commutative
rings, their multiplicative normalization and promotion to `EuclideanDomain` on integral domains,
field and integer separation witnesses, Motzkin's minimal Euclidean function, and Samuel's
multiplicative growth inequalities:

- **Euclidean functions and invariances**: `EuclideanDomain.IsEuclideanFunction`, division
  extension to zero dividends (`EuclideanDomain.isEuclideanFunction_iff_forall`,
  `EuclideanDomain.IsEuclideanFunction.exists_div_mod`), invariance under unit multiplication,
  negation, ring isomorphisms, and post-composition with strictly monotone maps on $\mathbb{N}$.
- **Multiplicative normalization**: `EuclideanDomain.mulNorm` defined by
  $g(x) = \inf \{ f(x c) \mid c \in R \setminus \{0\} \}$, unit and sign invariance, attainment and
  monotonicity $g(a) \le g(a b)$, preservation of the Euclidean property on nontrivial domains
  (`EuclideanDomain.IsEuclideanFunction.mulNorm`), and canonical promotion to `EuclideanDomain`
  (`EuclideanDomain.IsEuclideanFunction.toEuclideanDomain`).
- **Field characterization and integer witnesses**: characterization of when the constant-zero map
  is Euclidean (`EuclideanDomain.isEuclideanFunction_const_zero_iff`,
  `EuclideanDomain.isEuclideanFunction_const_zero_iff_isField`), field witnesses, and positive and
  negative witnesses on $\mathbb{Z}$ (`EuclideanDomain.isEuclideanFunction_int_natAbs`,
  `EuclideanDomain.not_isEuclideanFunction_const_zero`).
- **Motzkin's minimal Euclidean function and Samuel's growth**: pointwise infimum
  `EuclideanDomain.minimalEuclideanFunction` ($\phi_R$), Motzkin's theorem that $\phi_R$ is itself
  Euclidean whenever $R$ admits a Euclidean function
  (`EuclideanDomain.isEuclideanFunction_minimalEuclideanFunction`), isomorphism and unit
  invariance, characterization of units via $\phi_R(b) = 0$
  (`EuclideanDomain.minimalEuclideanFunction_eq_zero_iff`), sublevel recurrence characterization
  (`EuclideanDomain.minimalEuclideanFunction_le_iff`), and Samuel's multiplicative monotonicity and
  strict growth on non-units (`EuclideanDomain.minimalEuclideanFunction_le_mul_right`,
  `EuclideanDomain.minimalEuclideanFunction_lt_mul_right`,
  `EuclideanDomain.minimalEuclideanFunction_mul_eq_left_iff_isUnit`).

## Main declarations

- `EuclideanDomain.IsEuclideanFunction`: predicate that $f : R \to \mathbb{N}$ admits Euclidean
  division on $R \setminus \{0\}$.
- `EuclideanDomain.mulNorm`: multiplicative normalization
  $x \mapsto \inf \{ f(x c) \mid c \in R \setminus \{0\} \}$.
- `EuclideanDomain.IsEuclideanFunction.mulNorm`,
  `EuclideanDomain.IsEuclideanFunction.toEuclideanDomain`: Euclidean preservation of `mulNorm` and
  promotion to `EuclideanDomain` on nontrivial integral domains.
- `EuclideanDomain.isEuclideanFunction_const_zero_iff`,
  `EuclideanDomain.isEuclideanFunction_const_zero_iff_isField`: characterization of rings on which
  $x \mapsto 0$ is Euclidean.
- `EuclideanDomain.minimalEuclideanFunction`: Motzkin's minimal Euclidean function $\phi_R$.
- `EuclideanDomain.isEuclideanFunction_minimalEuclideanFunction`: Motzkin's theorem that $\phi_R$
  is Euclidean whenever $R$ admits a Euclidean function.
- `EuclideanDomain.minimalEuclideanFunction_eq_zero_iff`,
  `EuclideanDomain.minimalEuclideanFunction_le_iff`: unit characterization and sublevel recurrence
  for $\phi_R$.
- `EuclideanDomain.minimalEuclideanFunction_le_mul_right`,
  `EuclideanDomain.minimalEuclideanFunction_lt_mul_right`,
  `EuclideanDomain.minimalEuclideanFunction_mul_eq_left_iff_isUnit`: Samuel's multiplicative
  monotonicity and strict growth on non-units in domains without zero divisors.
-/

@[expose] public section

namespace EuclideanDomain

section EuclideanFunctions

variable {R : Type*} [CommRing R]

/-- A function $f : R \to \mathbb{N}$ on a commutative ring $R$ is a Euclidean function on
$R \setminus \{0\}$ if for all non-zero $a, b \in R$ there exist $q, r \in R$ such that
$a = q b + r$ and either $r = 0$ or $f(r) < f(b)$. -/
def IsEuclideanFunction (f : R → ℕ) : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b)

/-- Definitional equality for `EuclideanDomain.IsEuclideanFunction`. -/
lemma isEuclideanFunction_def (f : R → ℕ) :
    IsEuclideanFunction f =
      (∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b)) :=
  rfl

/-- Unfolding equivalence characterizing `EuclideanDomain.IsEuclideanFunction`. -/
@[simp, grind =]
theorem isEuclideanFunction_iff {f : R → ℕ} :
    IsEuclideanFunction f ↔
      ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b) :=
  Iff.rfl

/-- A function $f : R \to \mathbb{N}$ on a commutative ring $R$ is a Euclidean function on
$R \setminus \{0\}$ if and only if Euclidean division holds for all dividends $a \in R$ and all
non-zero divisors $b \in R \setminus \{0\}$. -/
theorem isEuclideanFunction_iff_forall {f : R → ℕ} :
    IsEuclideanFunction f ↔
      ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b) := by
  refine ⟨fun hf a b hb ↦ ?_, fun hf a b _ hb ↦ hf a b hb⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, 0, by ring, Or.inl rfl⟩
  · exact hf a b ha hb

/-- Every Euclidean function $f : R \to \mathbb{N}$ on a commutative ring $R$ admits Euclidean
division for arbitrary dividends $a \in R$ and non-zero divisors $b \in R \setminus \{0\}$. -/
theorem IsEuclideanFunction.exists_div_mod {f : R → ℕ} (hf : IsEuclideanFunction f) (a : R)
    {b : R} (hb : b ≠ 0) : ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b) :=
  isEuclideanFunction_iff_forall.mp hf a b hb

/-- Precomposing a Euclidean function $f : R \to \mathbb{N}$ with left multiplication by a unit
$u \in R^\times$ yields a Euclidean function on $R$. -/
theorem IsEuclideanFunction.comp_mul_left {f : R → ℕ} (hf : IsEuclideanFunction f) {u : R}
    (hu : IsUnit u) : IsEuclideanFunction (fun x ↦ f (u * x)) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  rcases hu with ⟨u, rfl⟩
  have hub : (u : R) * b ≠ 0 := by
    intro h
    apply hb
    calc b = (↑u⁻¹ : R) * ((u : R) * b) := by simp [← mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨q, r', hqr', hr'⟩ := hf.exists_div_mod ((u : R) * a) hub
  refine ⟨q, (↑u⁻¹ : R) * r', ?_, ?_⟩
  · calc a = (↑u⁻¹ : R) * ((u : R) * a) := by simp [← mul_assoc]
      _ = (↑u⁻¹ : R) * (q * ((u : R) * b) + r') := by rw [hqr']
      _ = q * ((↑u⁻¹ : R) * (u : R) * b) + (↑u⁻¹ : R) * r' := by ring
      _ = q * b + (↑u⁻¹ : R) * r' := by simp
  · rcases hr' with rfl | hr'
    · exact Or.inl (mul_zero _)
    · right
      have hur : (u : R) * ((↑u⁻¹ : R) * r') = r' := by simp [← mul_assoc]
      rwa [hur]

/-- For any unit $u \in R^\times$ in a commutative ring $R$, $x \mapsto f(u x)$ is a Euclidean
function if and only if $f$ is a Euclidean function. -/
theorem isEuclideanFunction_comp_mul_left_iff {f : R → ℕ} {u : R} (hu : IsUnit u) :
    IsEuclideanFunction (fun x ↦ f (u * x)) ↔ IsEuclideanFunction f := by
  constructor
  · intro h
    rcases hu with ⟨u, rfl⟩
    have hcomp := h.comp_mul_left (Units.isUnit u⁻¹)
    have hfun : (fun x : R ↦ f ((u : R) * ((↑u⁻¹ : R) * x))) = f := by
      ext x
      simp [← mul_assoc]
    rwa [hfun] at hcomp
  · exact fun hf ↦ hf.comp_mul_left hu

/-- Precomposing a Euclidean function $f : R \to \mathbb{N}$ with right multiplication by a unit
$u \in R^\times$ yields a Euclidean function on $R$. -/
theorem IsEuclideanFunction.comp_mul_right {f : R → ℕ} (hf : IsEuclideanFunction f) {u : R}
    (hu : IsUnit u) : IsEuclideanFunction (fun x ↦ f (x * u)) := by
  have hfun : (fun x ↦ f (x * u)) = (fun x ↦ f (u * x)) := by
    ext x
    exact congrArg f (mul_comm x u)
  rw [hfun]
  exact hf.comp_mul_left hu

/-- For any unit $u \in R^\times$ in a commutative ring $R$, $x \mapsto f(x u)$ is a Euclidean
function if and only if $f$ is a Euclidean function. -/
theorem isEuclideanFunction_comp_mul_right_iff {f : R → ℕ} {u : R} (hu : IsUnit u) :
    IsEuclideanFunction (fun x ↦ f (x * u)) ↔ IsEuclideanFunction f := by
  have hfun : (fun x ↦ f (x * u)) = (fun x ↦ f (u * x)) := by
    ext x
    exact congrArg f (mul_comm x u)
  rw [hfun]
  exact isEuclideanFunction_comp_mul_left_iff hu

/-- Precomposing a Euclidean function $f : R \to \mathbb{N}$ with negation yields a Euclidean
function on $R$. -/
theorem IsEuclideanFunction.comp_neg {f : R → ℕ} (hf : IsEuclideanFunction f) :
    IsEuclideanFunction (fun x ↦ f (-x)) := by
  simpa only [neg_one_mul] using hf.comp_mul_left isUnit_one.neg

/-- On any commutative ring $R$, $x \mapsto f(-x)$ is a Euclidean function if and only if $f$ is a
Euclidean function. -/
theorem isEuclideanFunction_comp_neg_iff {f : R → ℕ} :
    IsEuclideanFunction (fun x ↦ f (-x)) ↔ IsEuclideanFunction f := by
  simpa only [neg_one_mul] using isEuclideanFunction_comp_mul_left_iff (f := f) isUnit_one.neg

/-- Transporting a Euclidean function along a ring isomorphism $e : S \simeq_{+\star} R$ yields a
Euclidean function on $S$. -/
theorem IsEuclideanFunction.comp_ringEquiv {S : Type*} [CommRing S] {f : R → ℕ}
    (hf : IsEuclideanFunction f) (e : S ≃+* R) : IsEuclideanFunction (fun x ↦ f (e x)) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  have heb : e b ≠ 0 := fun h ↦ hb (e.injective (h.trans e.map_zero.symm))
  obtain ⟨q, r, hqr, hr⟩ := hf.exists_div_mod (e a) heb
  refine ⟨e.symm q, e.symm r, ?_, ?_⟩
  · apply e.injective
    simp only [map_add, map_mul, RingEquiv.apply_symm_apply, hqr]
  · rcases hr with rfl | hr
    · exact Or.inl (map_zero e.symm)
    · right
      simpa only [RingEquiv.apply_symm_apply] using hr

/-- Precomposing $f : R \to \mathbb{N}$ with a ring isomorphism $e : S \simeq_{+\star} R$ yields a
Euclidean function on $S$ if and only if $f$ is a Euclidean function on $R$. -/
theorem isEuclideanFunction_comp_ringEquiv_iff {S : Type*} [CommRing S] (e : S ≃+* R)
    {f : R → ℕ} : IsEuclideanFunction (fun x ↦ f (e x)) ↔ IsEuclideanFunction f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.comp_ringEquiv e⟩
  simpa only [RingEquiv.apply_symm_apply] using h.comp_ringEquiv e.symm

/-- Post-composing a Euclidean function $f : R \to \mathbb{N}$ with a strictly monotone map
$g : \mathbb{N} \to \mathbb{N}$ yields a Euclidean function on $R$. -/
theorem IsEuclideanFunction.of_strictMono_comp {f : R → ℕ} (hf : IsEuclideanFunction f)
    {g : ℕ → ℕ} (hg : StrictMono g) : IsEuclideanFunction (g ∘ f) :=
  fun a b ha hb ↦ by
    obtain ⟨q, r, hqr, hr⟩ := hf a b ha hb
    exact ⟨q, r, hqr, hr.imp id fun hlt ↦ hg hlt⟩

end EuclideanFunctions

section MulNormCommRing

variable {R : Type*} [CommRing R]

/-- Multiplicative normalization of $f : R \to \mathbb{N}$ on a commutative ring $R$, defined by
$\mathrm{mulNorm}_f(x) = \inf \{ f(x c) \mid c \in R \setminus \{0\} \}$. -/
noncomputable def mulNorm (f : R → ℕ) (x : R) : ℕ :=
  sInf {n : ℕ | ∃ c : R, c ≠ 0 ∧ f (x * c) = n}

/-- Definitional equality for `EuclideanDomain.mulNorm`. -/
lemma mulNorm_def (f : R → ℕ) (x : R) :
    mulNorm f x = sInf {n : ℕ | ∃ c : R, c ≠ 0 ∧ f (x * c) = n} :=
  rfl

/-- On any commutative ring $R$, $\mathrm{mulNorm}_f(x) \le f(x c)$ for every non-zero $c \in R$. -/
theorem mulNorm_le_of_ne_zero (f : R → ℕ) (x : R) {c : R} (hc : c ≠ 0) :
    mulNorm f x ≤ f (x * c) :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Multiplicative normalization is invariant under left multiplication by any unit
$u \in R^\times$. -/
theorem mulNorm_unit_mul (f : R → ℕ) {u : R} (hu : IsUnit u) (x : R) :
    mulNorm f (u * x) = mulNorm f x := by
  rw [mulNorm_def, mulNorm_def]
  congr 1
  rcases hu with ⟨u, rfl⟩
  ext n
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(u : R) * c, ?_, congrArg f (by ring)⟩
    intro h
    apply hc
    calc c = (↑u⁻¹ : R) * ((u : R) * c) := by simp [← mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(↑u⁻¹ : R) * d, ?_, ?_⟩
    · intro h
      apply hd
      calc d = (u : R) * ((↑u⁻¹ : R) * d) := by simp [← mul_assoc]
        _ = 0 := by rw [h, mul_zero]
    · apply congrArg f
      calc (u : R) * x * ((↑u⁻¹ : R) * d)
          = x * ((u : R) * (↑u⁻¹ : R) * d) := by ring
        _ = x * d := by simp

/-- Multiplicative normalization is invariant under right multiplication by any unit
$u \in R^\times$. -/
theorem mulNorm_mul_unit (f : R → ℕ) {u : R} (hu : IsUnit u) (x : R) :
    mulNorm f (x * u) = mulNorm f x := by
  rw [mul_comm, mulNorm_unit_mul f hu x]

/-- Multiplicative normalization is invariant under negation. -/
@[simp]
theorem mulNorm_neg (f : R → ℕ) (x : R) : mulNorm f (-x) = mulNorm f x := by
  simpa only [neg_one_mul] using mulNorm_unit_mul f isUnit_one.neg x

end MulNormCommRing

section MulNormNontrivial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- On a nontrivial commutative ring $R$, the infimum defining `EuclideanDomain.mulNorm` is
attained at some non-zero multiplier $c \in R \setminus \{0\}$. -/
theorem exists_ne_zero_mul_eq_mulNorm (f : R → ℕ) (x : R) :
    ∃ c : R, c ≠ 0 ∧ f (x * c) = mulNorm f x := by
  have hne : {n : ℕ | ∃ c : R, c ≠ 0 ∧ f (x * c) = n}.Nonempty :=
    ⟨f (x * 1), 1, one_ne_zero, rfl⟩
  exact Nat.sInf_mem hne

/-- On a nontrivial commutative ring $R$, $\mathrm{mulNorm}_f(x) \le f(x)$ for every $x \in R$. -/
theorem mulNorm_le_self (f : R → ℕ) (x : R) : mulNorm f x ≤ f x := by
  simpa only [mul_one] using mulNorm_le_of_ne_zero f x (one_ne_zero (α := R))

end MulNormNontrivial

section MulNormNoZeroDivisors

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- In a commutative ring $R$ without zero divisors, $\mathrm{mulNorm}_f(a) \le
\mathrm{mulNorm}_f(a b)$ for every $a \in R$ and non-zero $b \in R \setminus \{0\}$. -/
theorem mulNorm_le_mul_right (f : R → ℕ) (a : R) {b : R} (hb : b ≠ 0) :
    mulNorm f a ≤ mulNorm f (a * b) := by
  have : Nontrivial R := ⟨⟨b, 0, hb⟩⟩
  obtain ⟨c, hc, hfc⟩ := exists_ne_zero_mul_eq_mulNorm f (a * b)
  rw [← hfc, mul_assoc]
  exact mulNorm_le_of_ne_zero f a (mul_ne_zero hb hc)

end MulNormNoZeroDivisors

section MulNormDomain

variable {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]

/-- On a nontrivial commutative ring $R$ without zero divisors, the multiplicative normalization
`EuclideanDomain.mulNorm` of any Euclidean function $f : R \to \mathbb{N}$ is again a Euclidean
function on $R$. -/
theorem IsEuclideanFunction.mulNorm {f : R → ℕ} (hf : IsEuclideanFunction f) :
    IsEuclideanFunction (EuclideanDomain.mulNorm f) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  obtain ⟨c, hc, hfc⟩ := exists_ne_zero_mul_eq_mulNorm f b
  obtain ⟨q, r, hqr, hr⟩ := hf.exists_div_mod a (mul_ne_zero hb hc)
  refine ⟨q * c, r, by rw [hqr]; ring, ?_⟩
  rcases hr with rfl | hr
  · exact Or.inl rfl
  · exact Or.inr ((mulNorm_le_self f r).trans_lt (hr.trans_eq hfc))

/-- Every nontrivial commutative ring $R$ without zero divisors admitting a Euclidean function
$f : R \to \mathbb{N}$ carries a `EuclideanDomain` structure induced by its multiplicative
normalization `EuclideanDomain.mulNorm`. -/
@[instance_reducible]
noncomputable def IsEuclideanFunction.toEuclideanDomain {f : R → ℕ}
    (hf : IsEuclideanFunction f) : EuclideanDomain R :=
  let g : R → ℕ := EuclideanDomain.mulNorm f
  let deg : R → ℕ := fun x ↦ by classical exact if x = 0 then 0 else g x + 1
  have hdiv : ∀ (a : R) {b : R}, b ≠ 0 → ∃ q r : R, b * q + r = a ∧ (r = 0 ∨ g r < g b) :=
    fun a {b} hb ↦ by
      obtain ⟨q, r, hqr, hr⟩ := hf.mulNorm.exists_div_mod a hb
      exact ⟨q, r, by rw [hqr, mul_comm], hr⟩
  { quotient := fun a b ↦ by classical exact if hb : b = 0 then 0 else (hdiv a hb).choose
    quotient_zero := fun _ ↦ by simp
    remainder := fun a b ↦ by
      classical exact if hb : b = 0 then a else (hdiv a hb).choose_spec.choose
    quotient_mul_add_remainder_eq := fun a b ↦ by
      classical
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceDIte]
        exact (hdiv a hb).choose_spec.choose_spec.1
    r := InvImage (· < ·) deg
    r_wellFounded := InvImage.wf deg wellFounded_lt
    remainder_lt := fun a {b} hb ↦ by
      classical
      simp only [hb, ↓reduceDIte, ↓reduceIte, InvImage, deg]
      rcases (hdiv a hb).choose_spec.choose_spec.2 with h0 | hlt
      · simp [h0]
      · split_ifs
        · exact Nat.succ_pos _
        · exact Nat.add_lt_add_right hlt 1
    mul_left_not_lt := fun a {b} hb ↦ by
      classical
      simp only [InvImage, deg, not_lt]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hab, ↓reduceIte]
        exact Nat.add_le_add_right (mulNorm_le_mul_right f a hb) 1 }

end MulNormDomain

section ConstZeroCommRing

variable {R : Type*} [CommRing R]

/-- On a commutative ring $R$, the constant-zero function $x \mapsto 0$ is a Euclidean function if
and only if every non-zero element of $R$ is a unit. -/
theorem isEuclideanFunction_const_zero_iff :
    IsEuclideanFunction (fun _ : R ↦ 0) ↔ ∀ b : R, b ≠ 0 → IsUnit b := by
  constructor
  · intro hf b hb
    obtain ⟨q, r, hqr, rfl | hr⟩ := hf.exists_div_mod 1 hb
    · exact isUnit_iff_exists_inv.mpr ⟨q, by rw [mul_comm, hqr, add_zero]⟩
    · exact absurd hr (Nat.lt_irrefl 0)
  · intro hu
    rw [isEuclideanFunction_iff_forall]
    intro a b hb
    rcases hu b hb with ⟨u, rfl⟩
    refine ⟨a * (↑u⁻¹ : R), 0, ?_, Or.inl rfl⟩
    simp [mul_assoc]

/-- On a nontrivial commutative ring $R$, the constant-zero function $x \mapsto 0$ is a Euclidean
function if and only if $R$ is a field (`IsField R`). -/
theorem isEuclideanFunction_const_zero_iff_isField [Nontrivial R] :
    IsEuclideanFunction (fun _ : R ↦ 0) ↔ IsField R := by
  rw [isEuclideanFunction_const_zero_iff]
  refine ⟨fun h ↦ ⟨exists_pair_ne R, mul_comm, fun {b} hb ↦ isUnit_iff_exists_inv.mp (h b hb)⟩,
    fun h b hb ↦ isUnit_iff_exists_inv.mpr (h.mul_inv_cancel hb)⟩

end ConstZeroCommRing

section FieldAndIntWitnesses

/-- On any field $K$, the constant-zero function $x \mapsto 0$ is a Euclidean function. -/
theorem isEuclideanFunction_field_const_zero (K : Type*) [Field K] :
    IsEuclideanFunction (fun _ : K ↦ 0) :=
  (isEuclideanFunction_const_zero_iff_isField (R := K)).mpr (Field.toIsField K)

/-- Every field $K$ admits a Euclidean function. -/
theorem exists_isEuclideanFunction_field (K : Type*) [Field K] :
    ∃ f : K → ℕ, IsEuclideanFunction f :=
  ⟨fun _ ↦ 0, isEuclideanFunction_field_const_zero K⟩

/-- The standard absolute value $x \mapsto |x|$ (`Int.natAbs`) on $\mathbb{Z}$ is a Euclidean
function. -/
theorem isEuclideanFunction_int_natAbs : IsEuclideanFunction (fun x : ℤ ↦ x.natAbs) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  refine ⟨a / b, a % b, (Int.ediv_mul_add_emod a b).symm, Or.inr ?_⟩
  have h1 := Int.emod_nonneg a hb
  have h2 := Int.emod_lt a hb
  omega

/-- There exists a Euclidean function on $\mathbb{Z}$. -/
theorem exists_isEuclideanFunction_int : ∃ f : ℤ → ℕ, IsEuclideanFunction f :=
  ⟨fun x ↦ x.natAbs, isEuclideanFunction_int_natAbs⟩

/-- There exists a commutative integral domain admitting a Euclidean function. -/
theorem exists_nontrivial_isEuclideanFunction :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (f : R → ℕ), IsEuclideanFunction f :=
  ⟨ℤ, inferInstance, inferInstance, fun x ↦ x.natAbs, isEuclideanFunction_int_natAbs⟩

/-- The constant-zero function on $\mathbb{Z}$ is not a Euclidean function. -/
theorem not_isEuclideanFunction_const_zero : ¬ IsEuclideanFunction (fun _ : ℤ ↦ 0) := by
  intro h
  obtain ⟨q, r, hqr, rfl | hr⟩ := h 1 2 one_ne_zero two_ne_zero
  · omega
  · exact Nat.lt_irrefl 0 hr

/-- There exists a function $\mathbb{Z} \to \mathbb{N}$ that is not a Euclidean function. -/
theorem exists_not_isEuclideanFunction : ∃ f : ℤ → ℕ, ¬ IsEuclideanFunction f :=
  ⟨fun _ ↦ 0, not_isEuclideanFunction_const_zero⟩

end FieldAndIntWitnesses

section MotzkinMinimalEuclideanFunction

/-- Motzkin's minimal Euclidean function $\phi_R : R \to \mathbb{N}$ on a commutative ring $R$,
defined as the pointwise infimum
$\phi_R(x) = \inf \{ f(x) \mid f : R \to \mathbb{N} \text{ is a Euclidean function on } R \}$. -/
noncomputable def minimalEuclideanFunction (R : Type*) [CommRing R] (x : R) : ℕ :=
  sInf {n : ℕ | ∃ f : R → ℕ, IsEuclideanFunction f ∧ f x = n}

/-- Definitional equality for `EuclideanDomain.minimalEuclideanFunction`. -/
lemma minimalEuclideanFunction_def (R : Type*) [CommRing R] (x : R) :
    minimalEuclideanFunction R x = sInf {n : ℕ | ∃ f : R → ℕ, IsEuclideanFunction f ∧ f x = n} :=
  rfl

section CommRing

variable {R : Type*} [CommRing R]

private lemma minimalEuclideanFunction_eq_zero_of_not_exists
    (h : ¬ ∃ f : R → ℕ, IsEuclideanFunction f) (x : R) :
    minimalEuclideanFunction R x = 0 := by
  rw [minimalEuclideanFunction_def]
  have hemp : {n : ℕ | ∃ f : R → ℕ, IsEuclideanFunction f ∧ f x = n} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf, _⟩
    exact h ⟨f, hf⟩
  rw [hemp, Nat.sInf_empty]

/-- For every Euclidean function $f : R \to \mathbb{N}$ on a commutative ring $R$ and every
$x \in R$, $\phi_R(x) \le f(x)$. -/
theorem minimalEuclideanFunction_le {f : R → ℕ} (hf : IsEuclideanFunction f) (x : R) :
    minimalEuclideanFunction R x ≤ f x :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- If $R$ admits a Euclidean function, then for every $b \in R$ there exists a Euclidean function
$f : R \to \mathbb{N}$ attaining the minimal value $f(b) = \phi_R(b)$. -/
theorem exists_isEuclideanFunction_apply_eq (h : ∃ f : R → ℕ, IsEuclideanFunction f) (b : R) :
    ∃ f : R → ℕ, IsEuclideanFunction f ∧ f b = minimalEuclideanFunction R b := by
  rcases h with ⟨f₀, hf₀⟩
  have hne : {n : ℕ | ∃ f : R → ℕ, IsEuclideanFunction f ∧ f b = n}.Nonempty :=
    ⟨f₀ b, f₀, hf₀, rfl⟩
  exact Nat.sInf_mem hne

/-- **Motzkin's Minimal Euclidean Function Theorem**: if a commutative ring $R$ admits a Euclidean
function, then the pointwise minimum $\phi_R$ of all Euclidean functions on $R$ is itself a
Euclidean function on $R$. -/
theorem isEuclideanFunction_minimalEuclideanFunction (h : ∃ f : R → ℕ, IsEuclideanFunction f) :
    IsEuclideanFunction (minimalEuclideanFunction R) := by
  intro a b ha hb
  obtain ⟨f, hf, hfb⟩ := exists_isEuclideanFunction_apply_eq h b
  obtain ⟨q, r, hqr, rfl | hr⟩ := hf a b ha hb
  · exact ⟨q, 0, hqr, Or.inl rfl⟩
  · exact ⟨q, r, hqr, Or.inr ((minimalEuclideanFunction_le hf r).trans_lt (hr.trans_eq hfb))⟩

/-- For any commutative ring $R$, $\phi_R(0) = 0$. -/
@[simp]
theorem minimalEuclideanFunction_zero : minimalEuclideanFunction R 0 = 0 := by
  classical
  by_cases h : ∃ f : R → ℕ, IsEuclideanFunction f
  · rcases h with ⟨f, hf⟩
    let g : R → ℕ := fun x ↦ if x = 0 then 0 else f x
    have hg : IsEuclideanFunction g := by
      intro a b ha hb
      obtain ⟨q, r, hqr, rfl | hr⟩ := hf a b ha hb
      · exact ⟨q, 0, hqr, Or.inl rfl⟩
      · refine ⟨q, r, hqr, Or.inr ?_⟩
        simp only [g, hb, ↓reduceIte]
        split_ifs
        · exact Nat.zero_lt_of_lt hr
        · exact hr
    have hle := minimalEuclideanFunction_le hg 0
    simp only [g, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  · exact minimalEuclideanFunction_eq_zero_of_not_exists h 0

/-- Motzkin's minimal Euclidean function commutes with ring isomorphisms: for any ring isomorphism
$e : S \simeq_{+\star} R$ and $x \in S$, $\phi_R(e(x)) = \phi_S(x)$. -/
theorem minimalEuclideanFunction_ringEquiv_apply {S : Type*} [CommRing S] (e : S ≃+* R) (x : S) :
    minimalEuclideanFunction R (e x) = minimalEuclideanFunction S x := by
  rw [minimalEuclideanFunction_def, minimalEuclideanFunction_def]
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun y ↦ f (e y), hf.comp_ringEquiv e, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun z ↦ g (e.symm z), hg.comp_ringEquiv e.symm, ?_⟩
    simp

/-- Motzkin's minimal Euclidean function $\phi_R$ is invariant under left multiplication by any
unit $u \in R^\times$: $\phi_R(u z) = \phi_R(z)$. -/
theorem minimalEuclideanFunction_unit_mul {u : R} (hu : IsUnit u) (z : R) :
    minimalEuclideanFunction R (u * z) = minimalEuclideanFunction R z := by
  rw [minimalEuclideanFunction_def, minimalEuclideanFunction_def]
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun x ↦ f (u * x), hf.comp_mul_left hu, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rcases hu with ⟨u, rfl⟩
    refine ⟨fun x ↦ f ((↑u⁻¹ : R) * x), hf.comp_mul_left (Units.isUnit u⁻¹), ?_⟩
    simp [← mul_assoc]

/-- Motzkin's minimal Euclidean function $\phi_R$ is invariant under right multiplication by any
unit $u \in R^\times$: $\phi_R(z u) = \phi_R(z)$. -/
theorem minimalEuclideanFunction_mul_unit {u : R} (hu : IsUnit u) (z : R) :
    minimalEuclideanFunction R (z * u) = minimalEuclideanFunction R z := by
  rw [mul_comm, minimalEuclideanFunction_unit_mul hu z]

/-- Motzkin's minimal Euclidean function $\phi_R$ is invariant under negation:
$\phi_R(-z) = \phi_R(z)$. -/
@[simp]
theorem minimalEuclideanFunction_neg (z : R) :
    minimalEuclideanFunction R (-z) = minimalEuclideanFunction R z := by
  simpa only [neg_one_mul] using minimalEuclideanFunction_unit_mul isUnit_one.neg z

/-- For any unit $b \in R^\times$ in a commutative ring $R$, $\phi_R(b) = 0$. -/
theorem minimalEuclideanFunction_eq_zero_of_isUnit {b : R} (hb : IsUnit b) :
    minimalEuclideanFunction R b = 0 := by
  classical
  by_cases h : ∃ f : R → ℕ, IsEuclideanFunction f
  · rcases h with ⟨f, hf⟩
    let g : R → ℕ := fun x ↦ if x = b then 0 else f x + 1
    have hg : IsEuclideanFunction g := by
      rw [isEuclideanFunction_iff_forall]
      intro a c hc
      rcases eq_or_ne c b with rfl | hcb
      · rcases hb with ⟨u, rfl⟩
        refine ⟨a * (↑u⁻¹ : R), 0, ?_, Or.inl rfl⟩
        simp [mul_assoc]
      · obtain ⟨q, r, hqr, rfl | hr⟩ := hf.exists_div_mod a hc
        · exact ⟨q, 0, hqr, Or.inl rfl⟩
        · refine ⟨q, r, hqr, Or.inr ?_⟩
          simp only [g, hcb, ↓reduceIte]
          split_ifs <;> omega
    have hle := minimalEuclideanFunction_le hg b
    simp only [g, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  · exact minimalEuclideanFunction_eq_zero_of_not_exists h b

/-- For any commutative ring $R$, $\phi_R(1) = 0$. -/
@[simp]
theorem minimalEuclideanFunction_one : minimalEuclideanFunction R 1 = 0 :=
  minimalEuclideanFunction_eq_zero_of_isUnit isUnit_one

/-- If a commutative ring $R$ admits a Euclidean function and $b \in R \setminus \{0\}$ satisfies
$\phi_R(b) = 0$, then $b$ is a unit in $R$. -/
theorem isUnit_of_minimalEuclideanFunction_eq_zero (h : ∃ f : R → ℕ, IsEuclideanFunction f)
    {b : R} (hb : b ≠ 0) (hb0 : minimalEuclideanFunction R b = 0) : IsUnit b := by
  have hmin := isEuclideanFunction_minimalEuclideanFunction h
  obtain ⟨q, r, hqr, rfl | hr⟩ := hmin.exists_div_mod 1 hb
  · exact isUnit_iff_exists_inv.mpr ⟨q, by rw [mul_comm, hqr, add_zero]⟩
  · rw [hb0] at hr
    exact absurd hr (Nat.not_lt_zero _)

/-- On a commutative ring $R$ admitting a Euclidean function, a non-zero element
$b \in R \setminus \{0\}$ satisfies $\phi_R(b) = 0$ if and only if $b \in R^\times$. -/
theorem minimalEuclideanFunction_eq_zero_iff (h : ∃ f : R → ℕ, IsEuclideanFunction f)
    {b : R} (hb : b ≠ 0) : minimalEuclideanFunction R b = 0 ↔ IsUnit b :=
  ⟨isUnit_of_minimalEuclideanFunction_eq_zero h hb, minimalEuclideanFunction_eq_zero_of_isUnit⟩

end CommRing

/-- On any field $K$, Motzkin's minimal Euclidean function vanishes identically: $\phi_K(x) = 0$
for all $x \in K$. -/
theorem minimalEuclideanFunction_field_eq_zero (K : Type*) [Field K] (x : K) :
    minimalEuclideanFunction K x = 0 :=
  Nat.eq_zero_of_le_zero (minimalEuclideanFunction_le (isEuclideanFunction_field_const_zero K) x)

section SublevelRecurrence

variable {R : Type*} [CommRing R]

/-- **Motzkin's Sublevel Recurrence Characterization**: on a commutative ring $R$ admitting a
Euclidean function, for $b \in R \setminus \{0\}$ and $n \in \mathbb{N}$, $\phi_R(b) \le n$ if and
only if every $a \in R$ admits $q, r \in R$ with $a = q b + r$ and either $r = 0$ or
$\phi_R(r) < n$. -/
theorem minimalEuclideanFunction_le_iff (h : ∃ f : R → ℕ, IsEuclideanFunction f)
    {b : R} (hb : b ≠ 0) (n : ℕ) :
    minimalEuclideanFunction R b ≤ n ↔
      ∀ a : R, ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ minimalEuclideanFunction R r < n) := by
  have hmin := isEuclideanFunction_minimalEuclideanFunction h
  constructor
  · intro hle a
    obtain ⟨q, r, hqr, rfl | hr⟩ := hmin.exists_div_mod a hb
    · exact ⟨q, 0, hqr, Or.inl rfl⟩
    · exact ⟨q, r, hqr, Or.inr (hr.trans_le hle)⟩
  · intro hdiv
    by_cases hle : minimalEuclideanFunction R b ≤ n
    · exact hle
    · push Not at hle
      classical
      let g : R → ℕ := fun x ↦ if x = b then n else minimalEuclideanFunction R x
      have hg : IsEuclideanFunction g := by
        rw [isEuclideanFunction_iff_forall]
        intro a c hc
        rcases eq_or_ne c b with rfl | hcb
        · obtain ⟨q, r, hqr, rfl | hr⟩ := hdiv a
          · exact ⟨q, 0, hqr, Or.inl rfl⟩
          · refine ⟨q, r, hqr, Or.inr ?_⟩
            have hrb : r ≠ c := by
              rintro rfl
              exact Nat.lt_asymm hr hle
            simp only [g, hrb, ↓reduceIte]
            exact hr
        · obtain ⟨q, r, hqr, rfl | hr⟩ := hmin.exists_div_mod a hc
          · exact ⟨q, 0, hqr, Or.inl rfl⟩
          · refine ⟨q, r, hqr, Or.inr ?_⟩
            simp only [g, hcb, ↓reduceIte]
            split_ifs with hrb
            · subst hrb
              exact hle.trans hr
            · exact hr
      have hgb := minimalEuclideanFunction_le hg b
      simp only [g, ↓reduceIte] at hgb
      exact hgb

end SublevelRecurrence

section MultiplicativeGrowth

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- In a commutative ring $R$ without zero divisors, $\phi_R(a) \le \phi_R(a b)$ for every
$a \in R$ and every non-zero $b \in R \setminus \{0\}$. -/
theorem minimalEuclideanFunction_le_mul_right (a : R) {b : R} (hb : b ≠ 0) :
    minimalEuclideanFunction R a ≤ minimalEuclideanFunction R (a * b) := by
  by_cases h : ∃ f : R → ℕ, IsEuclideanFunction f
  · have : Nontrivial R := ⟨⟨b, 0, hb⟩⟩
    have hmin := isEuclideanFunction_minimalEuclideanFunction h
    calc minimalEuclideanFunction R a
        ≤ mulNorm (minimalEuclideanFunction R) a := minimalEuclideanFunction_le hmin.mulNorm a
      _ ≤ mulNorm (minimalEuclideanFunction R) (a * b) := mulNorm_le_mul_right _ a hb
      _ ≤ minimalEuclideanFunction R (a * b) := mulNorm_le_self _ (a * b)
  · rw [minimalEuclideanFunction_eq_zero_of_not_exists h a]
    exact Nat.zero_le _

/-- In a commutative ring $R$ without zero divisors, $\phi_R(b) \le \phi_R(a b)$ for every
non-zero $a \in R \setminus \{0\}$ and every $b \in R$. -/
theorem minimalEuclideanFunction_le_mul_left {a : R} (ha : a ≠ 0) (b : R) :
    minimalEuclideanFunction R b ≤ minimalEuclideanFunction R (a * b) := by
  rw [mul_comm]
  exact minimalEuclideanFunction_le_mul_right b ha

/-- **Samuel's Strict Multiplicative Growth**: in a commutative ring $R$ without zero divisors
admitting a Euclidean function, $\phi_R(a) < \phi_R(a b)$ for all non-zero $a, b \in R$ whenever
$b \notin R^\times$. -/
theorem minimalEuclideanFunction_lt_mul_right (h : ∃ f : R → ℕ, IsEuclideanFunction f) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbu : ¬ IsUnit b) :
    minimalEuclideanFunction R a < minimalEuclideanFunction R (a * b) := by
  have hmin := isEuclideanFunction_minimalEuclideanFunction h
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  obtain ⟨q, r, hqr, hr⟩ := hmin a (a * b) ha hab
  have hr_eq : a * (1 - q * b) = r := by
    calc a * (1 - q * b) = a - q * (a * b) := by ring
      _ = (q * (a * b) + r) - q * (a * b) := by rw [← hqr]
      _ = r := by ring
  have hc : 1 - q * b ≠ 0 := by
    intro hc0
    have hbq : b * q = 1 := by
      rw [mul_comm]
      exact (sub_eq_zero.mp hc0).symm
    exact hbu (isUnit_iff_exists_inv.mpr ⟨q, hbq⟩)
  rcases hr with rfl | hlt
  · exact absurd hr_eq (mul_ne_zero ha hc)
  · rw [← hr_eq] at hlt
    exact (minimalEuclideanFunction_le_mul_right a hc).trans_lt hlt

/-- In a commutative ring $R$ without zero divisors admitting a Euclidean function, for all
non-zero $a, b \in R$, $\phi_R(a b) = \phi_R(a)$ if and only if $b \in R^\times$. -/
theorem minimalEuclideanFunction_mul_eq_left_iff_isUnit
    (h : ∃ f : R → ℕ, IsEuclideanFunction f) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    minimalEuclideanFunction R (a * b) = minimalEuclideanFunction R a ↔ IsUnit b :=
  ⟨fun heq ↦ by
    by_contra hbu
    exact (minimalEuclideanFunction_lt_mul_right h ha hb hbu).ne' heq,
    fun hu ↦ minimalEuclideanFunction_mul_unit hu a⟩

end MultiplicativeGrowth

end MotzkinMinimalEuclideanFunction

end EuclideanDomain
