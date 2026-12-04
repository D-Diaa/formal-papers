module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.GroupTheory.Index.Two

import Mathlib.GroupTheory.IndexNormal

/-!
# Anti-unitary Groups, Type-I / Type-II Dichotomy, and Twisted Factor Sets

An **anti-unitary symmetry group** $(G, H)$ consists of a group $G$ together with a subgroup
$H \le G$ of index $2$, the **unitary subgroup** (`PaperLib.Antiunitary.IsAntiunitaryGroup`).
Elements $h \in H$ represent unitary symmetries acting $\mathbb{C}$-linearly on state space,
whereas elements $T \in G \setminus H$ represent anti-unitary symmetries acting
conjugate-linearly. Because $[G : H] = 2$, $H$ is normal in $G$
(`PaperLib.Antiunitary.normal_of_index_two`), every square $T^2$ lies in $H$
(`PaperLib.Antiunitary.sq_mem_of_notMem`), and the quotient $G / H \cong \mathbb{Z}/2$ gives a
canonical multiplicative parity character `PaperLib.Antiunitary.antiunitaryParity` governing the
conjugation actions `PaperLib.Antiunitary.scalarAction` on $\mathbb{C}$ and
`PaperLib.Antiunitary.circleAction` on `Circle`.

An index-$2$ anti-unitary group $(G, H)$ falls into one of two mutually exclusive extension
types (referring here to the split vs. non-split dichotomy of the index-$2$ extension
$1 \to H \to G \to \mathbb{Z}/2 \to 1$, as distinct from the Type I/II/III magnetic-group
terminology of Dimmock and Wheeler for unitary, grey, and black-and-white groups):
* **Type I** (`PaperLib.Antiunitary.IsTypeI`): there exists an involution $T_0 \notin H$ with
  $T_0^2 = 1$; when $[G : H] = 2$, this means $G \cong H \rtimes \mathbb{Z}/2$ splits over $H$.
* **Type II** (`PaperLib.Antiunitary.IsTypeII`): $[G : H] = 2$ and no element outside $H$ has
  order $2$ (the extension is non-split).
In every finite anti-unitary group $(G, H)$, an element $T_0 \notin H$ of minimal order exists
(`PaperLib.Antiunitary.exists_isMinimalOrderOutside_of_finite`) and necessarily has order $2^n$
for some $n \ge 1$ (`PaperLib.Antiunitary.orderOf_eq_two_pow_of_isMinimalOrderOutside`), with
$\mathrm{ord}(T_0) = 2$ in Type I and $\mathrm{ord}(T_0) \ge 4$ in Type II.

Projective representations $\hat{g} = M(g) K_{s(g)}$ with $U(1)$-valued factor set
$\omega : G \times G \to U(1)$ satisfy the $\mathbb{Z}/2$-twisted $2$-cocycle identity
`PaperLib.Antiunitary.IsAntiunitaryFactorSet`:
$$\omega(g_1 g_2, g_3)\, \omega(g_1, g_2)
  = \sigma_{g_1}(\omega(g_2, g_3))\, \omega(g_1, g_2 g_3),$$
where $\sigma_{g_1}$ is complex conjugation when $g_1 \notin H$ and the identity when
$g_1 \in H$.

## Main declarations

* `PaperLib.Antiunitary.antiunitaryParity`, `PaperLib.Antiunitary.scalarAction`,
  `PaperLib.Antiunitary.scalarRingEquiv`, `PaperLib.Antiunitary.circleAction`,
  `PaperLib.Antiunitary.conjElement`: index-$2$ parity character, parity actions on $\mathbb{C}$
  and `Circle`, and conjugation $T_0^{-1} h T_0$.
* `PaperLib.Antiunitary.normal_of_index_two`, `PaperLib.Antiunitary.conjElement_mem_iff`,
  `PaperLib.Antiunitary.sq_mem_of_notMem`: normality of $H$, stability of $H$ under conjugation,
  and $T_0^2 \in H$.
* `PaperLib.Antiunitary.IsAntiunitaryGroup`, `PaperLib.Antiunitary.IsTypeI`,
  `PaperLib.Antiunitary.IsTypeII`, `PaperLib.Antiunitary.IsMinimalOrderOutside`: Type-I /
  Type-II dichotomy (`isTypeI_or_isTypeII`), existence of minimal-order outside elements
  (`exists_isMinimalOrderOutside_of_finite`), $2$-power order theorem
  (`orderOf_eq_two_pow_of_isMinimalOrderOutside`), and order characterizations
  (`isTypeI_iff_exists_orderOf_eq_two`, `isTypeI_iff_isMinimalOrderOutside_orderOf_eq_two`,
  `isTypeII_iff_forall_four_le_orderOf`).
* `PaperLib.Antiunitary.IsAntiunitaryFactorSet`, `PaperLib.Antiunitary.antiunitaryCoboundary`,
  `PaperLib.Antiunitary.IsAntiunitaryCoboundary`,
  `PaperLib.Antiunitary.AntiunitaryCohomologous`: twisted normalized $U(1)$-valued factor sets,
  unitary restriction to `TauCeti.IsFactorSet` (`IsAntiunitaryFactorSet.cocycle_unitary`),
  square-conjugation and `conjElement` relations (`antiunitary_sq_conj`, `conj_relation`), and
  coboundary rescaling (`IsAntiunitaryFactorSet.rescale`).
* Concrete Type-I witness on `Multiplicative (ZMod 2)` with `⊥`
  (`PaperLib.Antiunitary.zmodTwoBot_index`, `PaperLib.Antiunitary.typeINontrivialFactorSet`) and
  Type-II witness on `Multiplicative (ZMod 4)` with `PaperLib.Antiunitary.z4HalfSubgroup`
  (`PaperLib.Antiunitary.typeIINontrivialFactorSet`).
-/

public section

namespace PaperLib.Antiunitary

/-! ### Section 1: Index-2 Anti-unitary Subgroup Structure & Parity Action on `ℂ` / `Circle` -/

section ParityAndAction

variable {G : Type*} [Group G]

/-- The parity character `G →* Multiplicative (ZMod 2)` attached to an index-`2` subgroup `H`,
sending `H` to `1` (`0 : ZMod 2`) and `G \ H` to `Multiplicative.ofAdd 1`. -/
noncomputable def antiunitaryParity (H : Subgroup G) (hH : H.index = 2) :
    G →* Multiplicative (ZMod 2) :=
  H.indexTwoCharacter hH

/-- Definitional expansion of `PaperLib.Antiunitary.antiunitaryParity`. -/
theorem antiunitaryParity_def (H : Subgroup G) (hH : H.index = 2) :
    antiunitaryParity H hH = H.indexTwoCharacter hH := (rfl)

/-- On the unitary subgroup `H`, `antiunitaryParity H hH` takes the value `1`. -/
@[simp, grind =]
theorem antiunitaryParity_of_mem {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∈ H) :
    antiunitaryParity H hH g = 1 := by
  rw [antiunitaryParity_def]
  exact (H.indexTwoCharacter_eq_one_iff hH).mpr hg

/-- Outside `H`, `antiunitaryParity H hH` takes the nontrivial value `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem antiunitaryParity_of_notMem {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∉ H) :
    antiunitaryParity H hH g = Multiplicative.ofAdd 1 := by
  apply Multiplicative.toAdd.injective
  rw [antiunitaryParity_def, Subgroup.toAdd_indexTwoCharacter_of_notMem hH hg, toAdd_ofAdd]

/-- Additive `ZMod 2` value of `antiunitaryParity H hH` on `H`. -/
theorem toAdd_antiunitaryParity_of_mem {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∈ H) :
    (antiunitaryParity H hH g).toAdd = 0 := by simp [hg]

/-- Additive `ZMod 2` value of `antiunitaryParity H hH` outside `H`. -/
theorem toAdd_antiunitaryParity_of_notMem {H : Subgroup G} (hH : H.index = 2) {g : G}
    (hg : g ∉ H) : (antiunitaryParity H hH g).toAdd = 1 := by simp [hg]

/-- `antiunitaryParity H hH g = 1` holds if and only if `g ∈ H`. -/
@[simp]
theorem antiunitaryParity_eq_one_iff {H : Subgroup G} (hH : H.index = 2) {g : G} :
    antiunitaryParity H hH g = 1 ↔ g ∈ H := by
  rw [antiunitaryParity_def]
  exact H.indexTwoCharacter_eq_one_iff hH

/-- `antiunitaryParity H hH g = Multiplicative.ofAdd 1` holds if and only if `g ∉ H`. -/
@[simp]
theorem antiunitaryParity_eq_ofAdd_one_iff {H : Subgroup G} (hH : H.index = 2) {g : G} :
    antiunitaryParity H hH g = Multiplicative.ofAdd 1 ↔ g ∉ H := by
  refine ⟨fun h hg ↦ ?_, fun hg ↦ antiunitaryParity_of_notMem hH hg⟩
  rw [antiunitaryParity_of_mem hH hg] at h
  have h01 : (0 : ZMod 2) = 1 := by simpa using congrArg Multiplicative.toAdd h
  exact zero_ne_one h01

/-- The kernel of `antiunitaryParity H hH` is the unitary subgroup `H`. -/
@[simp]
theorem ker_antiunitaryParity {H : Subgroup G} (hH : H.index = 2) :
    (antiunitaryParity H hH).ker = H := by ext g; simp

/-- The parity-twisted action of `G` on `ℂ` relative to `H`: the identity on `H` and complex
conjugation `star` off `H`. -/
noncomputable def scalarAction (H : Subgroup G) (g : G) (c : ℂ) : ℂ := by
  classical exact if g ∈ H then c else star c

/-- Definitional expansion of `PaperLib.Antiunitary.scalarAction`. -/
theorem scalarAction_def (H : Subgroup G) (g : G) (c : ℂ) :
    scalarAction H g c = (by classical exact if g ∈ H then c else star c) := (rfl)

/-- For `g ∈ H`, `scalarAction H g` acts as the identity on `ℂ`. -/
@[simp, grind =]
theorem scalarAction_of_mem (H : Subgroup G) {g : G} (hg : g ∈ H) (c : ℂ) :
    scalarAction H g c = c := by classical simp [scalarAction_def, hg]

/-- For `g ∉ H`, `scalarAction H g` acts as complex conjugation `star` on `ℂ`. -/
@[simp, grind =]
theorem scalarAction_of_notMem (H : Subgroup G) {g : G} (hg : g ∉ H) (c : ℂ) :
    scalarAction H g c = star c := by classical simp [scalarAction_def, hg]

/-- The group identity `1 : G` acts trivially via `scalarAction`. -/
@[grind =]
theorem scalarAction_one (H : Subgroup G) (c : ℂ) : scalarAction H 1 c = c :=
  scalarAction_of_mem H H.one_mem c

/-- `scalarAction` preserves `0 : ℂ`. -/
@[simp, grind =]
theorem scalarAction_zero (H : Subgroup G) (g : G) : scalarAction H g 0 = 0 := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` preserves `1 : ℂ`. -/
@[simp, grind =]
theorem scalarAction_one_right (H : Subgroup G) (g : G) : scalarAction H g 1 = 1 := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` commutes with negation on `ℂ`. -/
@[simp]
theorem scalarAction_neg (H : Subgroup G) (g : G) (c : ℂ) :
    scalarAction H g (-c) = -scalarAction H g c := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` is additive in the scalar argument. -/
@[simp]
theorem scalarAction_add (H : Subgroup G) (g : G) (c₁ c₂ : ℂ) :
    scalarAction H g (c₁ + c₂) = scalarAction H g c₁ + scalarAction H g c₂ := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` preserves subtraction on `ℂ`. -/
@[simp]
theorem scalarAction_sub (H : Subgroup G) (g : G) (c₁ c₂ : ℂ) :
    scalarAction H g (c₁ - c₂) = scalarAction H g c₁ - scalarAction H g c₂ := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` preserves multiplication in `ℂ`. -/
@[simp]
theorem scalarAction_mul_val (H : Subgroup G) (g : G) (c₁ c₂ : ℂ) :
    scalarAction H g (c₁ * c₂) = scalarAction H g c₁ * scalarAction H g c₂ := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` is `ℝ`-linear (commutes with real scalar multiplication). -/
theorem scalarAction_smul (H : Subgroup G) (g : G) (r : ℝ) (c : ℂ) :
    scalarAction H g (r • c) = r • scalarAction H g c := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction` fixes real numbers embedded into `ℂ`. -/
@[simp]
theorem scalarAction_ofReal (H : Subgroup G) (g : G) (r : ℝ) :
    scalarAction H g (r : ℂ) = (r : ℂ) := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- Applying `scalarAction H g` twice yields the identity on `ℂ`. -/
@[simp]
theorem scalarAction_self (H : Subgroup G) (g : G) (c : ℂ) :
    scalarAction H g (scalarAction H g c) = c := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `scalarAction H g⁻¹` agrees with `scalarAction H g`. -/
@[simp]
theorem scalarAction_inv_left (H : Subgroup G) (g : G) (c : ℂ) :
    scalarAction H g⁻¹ c = scalarAction H g c := by
  classical
  by_cases hg : g ∈ H
  · simp [hg, H.inv_mem hg]
  · simp [hg, mt H.inv_mem_iff.mp hg]

/-- Multiplicativity of `scalarAction` when `H.index = 2`. -/
theorem scalarAction_mul {H : Subgroup G} (hH : H.index = 2) (g₁ g₂ : G) (c : ℂ) :
    scalarAction H (g₁ * g₂) c = scalarAction H g₁ (scalarAction H g₂ c) := by
  have hmul : g₁ * g₂ ∈ H ↔ (g₁ ∈ H ↔ g₂ ∈ H) := Subgroup.mul_mem_iff_of_index_two hH
  classical
  by_cases hg₁ : g₁ ∈ H <;> by_cases hg₂ : g₂ ∈ H
  · have hg₁₂ : g₁ * g₂ ∈ H := hmul.mpr (iff_of_true hg₁ hg₂); simp [hg₁, hg₂, hg₁₂]
  · have hg₁₂ : g₁ * g₂ ∉ H := mt hmul.mp (by simp [hg₁, hg₂]); simp [hg₁, hg₂, hg₁₂]
  · have hg₁₂ : g₁ * g₂ ∉ H := mt hmul.mp (by simp [hg₁, hg₂]); simp [hg₁, hg₂, hg₁₂]
  · have hg₁₂ : g₁ * g₂ ∈ H := hmul.mpr (iff_of_false hg₁ hg₂); simp [hg₁, hg₂, hg₁₂]

/-- The bundled ring automorphism `ℂ ≃+* ℂ` induced by `scalarAction H g`. -/
noncomputable def scalarRingEquiv (H : Subgroup G) (g : G) : ℂ ≃+* ℂ where
  toFun := scalarAction H g
  invFun := scalarAction H g
  left_inv := scalarAction_self H g
  right_inv := scalarAction_self H g
  map_mul' := scalarAction_mul_val H g
  map_add' := scalarAction_add H g

/-- Definitional expansion of `PaperLib.Antiunitary.scalarRingEquiv`. -/
theorem scalarRingEquiv_def (H : Subgroup G) (g : G) :
    scalarRingEquiv H g =
      { toFun := scalarAction H g
        invFun := scalarAction H g
        left_inv := scalarAction_self H g
        right_inv := scalarAction_self H g
        map_mul' := scalarAction_mul_val H g
        map_add' := scalarAction_add H g } := (rfl)

/-- Evaluation formula for `PaperLib.Antiunitary.scalarRingEquiv`. -/
@[simp, grind =]
theorem scalarRingEquiv_apply (H : Subgroup G) (g : G) (c : ℂ) :
    scalarRingEquiv H g c = scalarAction H g c := (rfl)

/-- `scalarRingEquiv H g` is involutive, so its inverse equals itself. -/
@[simp, grind =]
theorem scalarRingEquiv_symm (H : Subgroup G) (g : G) :
    (scalarRingEquiv H g).symm = scalarRingEquiv H g := (rfl)

/-- At `1 : G`, `scalarRingEquiv` is the identity ring equivalence on `ℂ`. -/
@[simp]
theorem scalarRingEquiv_one (H : Subgroup G) :
    scalarRingEquiv H 1 = RingEquiv.refl ℂ := by ext c; simp

/-- Composition law for `scalarRingEquiv` when `H.index = 2`. -/
theorem scalarRingEquiv_mul {H : Subgroup G} (hH : H.index = 2) (g₁ g₂ : G) :
    scalarRingEquiv H (g₁ * g₂) = (scalarRingEquiv H g₂).trans (scalarRingEquiv H g₁) := by
  ext c; exact scalarAction_mul hH g₁ g₂ c

/-- The parity-twisted action of `G` on the unit circle `Circle`: `z` for `g ∈ H` and `z⁻¹`
(complex conjugate on `Circle`) for `g ∉ H`. -/
noncomputable def circleAction (H : Subgroup G) (g : G) (z : Circle) : Circle := by
  classical exact if g ∈ H then z else z⁻¹

/-- Definitional expansion of `PaperLib.Antiunitary.circleAction`. -/
theorem circleAction_def (H : Subgroup G) (g : G) (z : Circle) :
    circleAction H g z = (by classical exact if g ∈ H then z else z⁻¹) := (rfl)

/-- For `g ∈ H`, `circleAction H g` acts as the identity on `Circle`. -/
@[simp, grind =]
theorem circleAction_of_mem (H : Subgroup G) {g : G} (hg : g ∈ H) (z : Circle) :
    circleAction H g z = z := by classical simp [circleAction_def, hg]

/-- For `g ∉ H`, `circleAction H g` acts as inversion (conjugation) on `Circle`. -/
@[simp, grind =]
theorem circleAction_of_notMem (H : Subgroup G) {g : G} (hg : g ∉ H) (z : Circle) :
    circleAction H g z = z⁻¹ := by classical simp [circleAction_def, hg]

/-- The group identity `1 : G` acts trivially via `circleAction`. -/
@[grind =]
theorem circleAction_one (H : Subgroup G) (z : Circle) : circleAction H 1 z = z :=
  circleAction_of_mem H H.one_mem z

/-- `circleAction` fixes `1 : Circle`. -/
@[simp, grind =]
theorem circleAction_one_right (H : Subgroup G) (g : G) : circleAction H g 1 = 1 := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- Coercion from `Circle` to `ℂ` intertwines `circleAction` with `scalarAction`. -/
@[simp, norm_cast]
theorem coe_circleAction (H : Subgroup G) (g : G) (z : Circle) :
    ((circleAction H g z : Circle) : ℂ) = scalarAction H g (z : ℂ) := by
  classical
  by_cases hg : g ∈ H
  · simp [hg]
  · rw [circleAction_of_notMem H hg, scalarAction_of_notMem H hg, Circle.coe_inv_eq_conj,
      Complex.star_def]

/-- `circleAction` preserves multiplication in `Circle`. -/
@[simp]
theorem circleAction_mul_val (H : Subgroup G) (g : G) (z w : Circle) :
    circleAction H g (z * w) = circleAction H g z * circleAction H g w := by
  classical by_cases hg : g ∈ H <;> simp [hg, mul_comm]

/-- `circleAction` commutes with inversion in `Circle`. -/
@[simp]
theorem circleAction_inv (H : Subgroup G) (g : G) (z : Circle) :
    circleAction H g z⁻¹ = (circleAction H g z)⁻¹ := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `circleAction` preserves division in `Circle`. -/
@[simp]
theorem circleAction_div (H : Subgroup G) (g : G) (z w : Circle) :
    circleAction H g (z / w) = circleAction H g z / circleAction H g w := by
  classical
  by_cases hg : g ∈ H
  · simp [hg]
  · simp only [circleAction_of_notMem H hg, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]

/-- `circleAction` preserves natural powers in `Circle`. -/
@[simp]
theorem circleAction_pow (H : Subgroup G) (g : G) (z : Circle) (n : ℕ) :
    circleAction H g (z ^ n) = circleAction H g z ^ n := by
  classical by_cases hg : g ∈ H <;> simp [hg, inv_pow]

/-- `circleAction` preserves integer powers in `Circle`. -/
@[simp]
theorem circleAction_zpow (H : Subgroup G) (g : G) (z : Circle) (n : ℤ) :
    circleAction H g (z ^ n) = circleAction H g z ^ n := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- Applying `circleAction H g` twice yields the identity on `Circle`. -/
@[simp]
theorem circleAction_self (H : Subgroup G) (g : G) (z : Circle) :
    circleAction H g (circleAction H g z) = z := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- `circleAction H g⁻¹` agrees with `circleAction H g`. -/
@[simp]
theorem circleAction_inv_left (H : Subgroup G) (g : G) (z : Circle) :
    circleAction H g⁻¹ z = circleAction H g z := by
  classical
  by_cases hg : g ∈ H
  · simp [hg, H.inv_mem hg]
  · simp [hg, mt H.inv_mem_iff.mp hg]

/-- Multiplicativity of `circleAction` when `H.index = 2`. -/
theorem circleAction_mul {H : Subgroup G} (hH : H.index = 2) (g₁ g₂ : G) (z : Circle) :
    circleAction H (g₁ * g₂) z = circleAction H g₁ (circleAction H g₂ z) := by
  apply Subtype.ext
  simpa only [coe_circleAction] using scalarAction_mul hH g₁ g₂ (z : ℂ)

/-- `scalarAction` intertwines the scalar action of `Circle` on `ℂ`. -/
@[simp]
theorem scalarAction_circle_smul (H : Subgroup G) (g : G) (z : Circle) (c : ℂ) :
    scalarAction H g (z • c) = circleAction H g z • scalarAction H g c := by
  simp [Circle.smul_def]

/-- Right-conjugation of `h` by `T₀`: `T₀⁻¹ * h * T₀`. -/
def conjElement (T₀ h : G) : G := T₀⁻¹ * h * T₀

/-- Definitional expansion of `PaperLib.Antiunitary.conjElement`. -/
theorem conjElement_def (T₀ h : G) : conjElement T₀ h = T₀⁻¹ * h * T₀ := (rfl)

/-- Conjugating `1 : G` gives `1`. -/
@[simp, grind =]
theorem conjElement_one (T₀ : G) : conjElement T₀ 1 = 1 := by simp [conjElement_def]

/-- `conjElement T₀` preserves multiplication. -/
@[simp, grind =]
theorem conjElement_mul (T₀ h₁ h₂ : G) :
    conjElement T₀ (h₁ * h₂) = conjElement T₀ h₁ * conjElement T₀ h₂ := by
  simp [conjElement_def, mul_assoc]

/-- `conjElement T₀` preserves inverses. -/
@[simp, grind =]
theorem conjElement_inv (T₀ h : G) : conjElement T₀ h⁻¹ = (conjElement T₀ h)⁻¹ := by
  simp [conjElement_def, mul_assoc]

/-- `conjElement T₀` preserves natural powers. -/
@[simp]
theorem conjElement_pow (T₀ h : G) (n : ℕ) : conjElement T₀ (h ^ n) = conjElement T₀ h ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Conjugating by `T₀⁻¹` then `T₀` cancels. -/
@[simp]
theorem conjElement_conjElement_inv (T₀ h : G) : conjElement T₀⁻¹ (conjElement T₀ h) = h := by
  simp [conjElement_def, mul_assoc]

/-- Conjugating by `T₀` then `T₀⁻¹` cancels. -/
@[simp]
theorem conjElement_inv_conjElement (T₀ h : G) : conjElement T₀ (conjElement T₀⁻¹ h) = h := by
  simp [conjElement_def, mul_assoc]

/-- Intertwining equation `T₀ * conjElement T₀ h = h * T₀`. -/
theorem mul_conjElement_eq (T₀ h : G) : T₀ * conjElement T₀ h = h * T₀ := by
  simp [conjElement_def, mul_assoc]

/-- Right-conjugation `conjElement T₀` is a bijection on `G`. -/
theorem conjElement_bijective (T₀ : G) : Function.Bijective (conjElement T₀) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (conjElement T₀⁻¹) h,
    fun h ↦ ⟨conjElement T₀⁻¹ h, conjElement_inv_conjElement T₀ h⟩⟩

/-- Every subgroup of index `2` in a group `G` is normal. -/
theorem normal_of_index_two {H : Subgroup G} (hH : H.index = 2) : H.Normal :=
  Subgroup.normal_of_index_eq_two hH

/-- Conjugation by any `T₀ : G` preserves membership in an index-`2` subgroup `H`. -/
@[simp]
theorem conjElement_mem_iff {H : Subgroup G} (hH : H.index = 2) (T₀ h : G) :
    conjElement T₀ h ∈ H ↔ h ∈ H := by
  have hN : H.Normal := normal_of_index_two hH
  refine ⟨fun hc ↦ ?_, fun hh ↦ ?_⟩
  · have hcc := hN.conj_mem _ hc T₀
    simpa [conjElement_def, mul_assoc] using hcc
  · simpa [conjElement_def, mul_assoc] using hN.conj_mem _ hh T₀⁻¹

/-- The square of any element outside an index-`2` subgroup `H` lies in `H`. -/
theorem sq_mem_of_notMem {H : Subgroup G} (hH : H.index = 2) {T₀ : G} (hT₀ : T₀ ∉ H) :
    T₀ ^ 2 ∈ H := by
  have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
  rw [← antiunitaryParity_eq_one_iff hH, map_pow, antiunitaryParity_of_notMem hH hT₀, h2]

private theorem mul_notMem_of_mem_of_notMem {H : Subgroup G} (hH : H.index = 2) {h T₀ : G}
    (hh : h ∈ H) (hT₀ : T₀ ∉ H) : h * T₀ ∉ H := by
  rw [Subgroup.mul_mem_iff_of_index_two hH]; simp [hh, hT₀]

private theorem notMem_mul_of_notMem_of_mem {H : Subgroup G} (hH : H.index = 2) {T₀ h : G}
    (hT₀ : T₀ ∉ H) (hh : h ∈ H) : T₀ * h ∉ H := by
  rw [Subgroup.mul_mem_iff_of_index_two hH]; simp [hT₀, hh]

/-- An odd power of an element outside an index-`2` subgroup `H` remains outside `H`. -/
theorem pow_notMem_of_odd {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∉ H)
    {d : ℕ} (hd : Odd d) : g ^ d ∉ H := by
  rw [← antiunitaryParity_eq_one_iff hH, map_pow, antiunitaryParity_of_notMem hH hg]
  intro h1
  have h0 : (d : ZMod 2) = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
  have hdvd : 2 ∣ d := (ZMod.natCast_eq_zero_iff d 2).mp h0
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd) hd

/-- In an index-`2` subgroup `H`, every element outside `H` has even order (`2 ∣ orderOf g`). -/
theorem two_dvd_orderOf_of_notMem {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∉ H) :
    2 ∣ orderOf g := by
  have h1 : antiunitaryParity H hH (g ^ orderOf g) = 1 := by rw [pow_orderOf_eq_one, map_one]
  rw [map_pow, antiunitaryParity_of_notMem hH hg] at h1
  have h0 : (orderOf g : ZMod 2) = 0 := by
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
  exact (ZMod.natCast_eq_zero_iff (orderOf g) 2).mp h0

end ParityAndAction

/-! ### Section 2: Type-I vs Type-II Anti-unitary Groups & Minimal-Order Outside Element -/

section TypeClassification

/-- Typeclass asserting that `(G, H)` is an **anti-unitary group**: `H` is a subgroup of `G` of
index `2` (the unitary subgroup). -/
class IsAntiunitaryGroup (G : Type*) [Group G] (H : Subgroup G) : Prop where
  /-- The unitary subgroup `H` has index `2` in `G`. -/
  index_eq_two : H.index = 2

/-- Characterization of `PaperLib.Antiunitary.IsAntiunitaryGroup`. -/
@[grind =]
theorem isAntiunitaryGroup_iff {G : Type*} [Group G] (H : Subgroup G) :
    IsAntiunitaryGroup G H ↔ H.index = 2 := ⟨fun h ↦ h.index_eq_two, fun h ↦ ⟨h⟩⟩

variable {G : Type*} [Group G]

/-- Predicate asserting that there exists an involution `T₀ ∉ H` satisfying `T₀ ^ 2 = 1`.
When `H.index = 2`, this characterizes **Type I** (split) anti-unitary groups `(G, H)`. Note
that unlike `IsTypeII`, this predicate does not bundle `H.index = 2`. -/
def IsTypeI (H : Subgroup G) : Prop := ∃ T₀ ∉ H, T₀ ^ 2 = 1

/-- Definitional expansion of `PaperLib.Antiunitary.IsTypeI`. -/
theorem isTypeI_def (H : Subgroup G) : IsTypeI H = ∃ T₀ ∉ H, T₀ ^ 2 = 1 := (rfl)

/-- Logical characterization of `PaperLib.Antiunitary.IsTypeI`. -/
theorem isTypeI_iff (H : Subgroup G) : IsTypeI H ↔ ∃ T₀ ∉ H, T₀ ^ 2 = 1 := Iff.rfl

/-- An anti-unitary group `(G, H)` is of **Type II** (non-split) if `H` has index `2` and `H`
is not of Type I (no element outside `H` squares to `1`). -/
def IsTypeII (H : Subgroup G) : Prop := H.index = 2 ∧ ¬ IsTypeI H

/-- Definitional expansion of `PaperLib.Antiunitary.IsTypeII`. -/
theorem isTypeII_def (H : Subgroup G) : IsTypeII H = (H.index = 2 ∧ ¬ IsTypeI H) := (rfl)

/-- Logical characterization of `PaperLib.Antiunitary.IsTypeII`. -/
theorem isTypeII_iff (H : Subgroup G) : IsTypeII H ↔ H.index = 2 ∧ ¬ IsTypeI H := Iff.rfl

/-- A Type-II unitary subgroup `H` has index `2`. -/
theorem IsTypeII.index_eq_two {H : Subgroup G} (h : IsTypeII H) : H.index = 2 := h.1

/-- A Type-II subgroup is not Type I. -/
theorem IsTypeII.not_isTypeI {H : Subgroup G} (h : IsTypeII H) : ¬ IsTypeI H := h.2

/-- **Dichotomy of anti-unitary groups**: every subgroup `H` of index `2` is either Type I or
Type II. -/
theorem isTypeI_or_isTypeII {H : Subgroup G} (hH : H.index = 2) : IsTypeI H ∨ IsTypeII H := by
  by_cases hI : IsTypeI H
  · exact Or.inl hI
  · exact Or.inr ⟨hH, hI⟩

/-- Type I and Type II are mutually exclusive. -/
theorem not_isTypeI_and_isTypeII (H : Subgroup G) : ¬ (IsTypeI H ∧ IsTypeII H) :=
  fun ⟨hI, hII⟩ ↦ hII.not_isTypeI hI

/-- Predicate asserting that `T₀` is an element outside `H` of minimal finite order:
`T₀ ∉ H`, `IsOfFinOrder T₀`, and `orderOf T₀ ≤ orderOf g` for every finite-order element
`g ∉ H`. Guarding by `IsOfFinOrder` prevents infinite-order elements (`orderOf g = 0`) from
artificially minimizing `orderOf`. -/
def IsMinimalOrderOutside (H : Subgroup G) (T₀ : G) : Prop :=
  T₀ ∉ H ∧ IsOfFinOrder T₀ ∧ ∀ g ∉ H, IsOfFinOrder g → orderOf T₀ ≤ orderOf g

/-- Definitional expansion of `PaperLib.Antiunitary.IsMinimalOrderOutside`. -/
theorem isMinimalOrderOutside_def (H : Subgroup G) (T₀ : G) :
    IsMinimalOrderOutside H T₀ =
      (T₀ ∉ H ∧ IsOfFinOrder T₀ ∧ ∀ g ∉ H, IsOfFinOrder g → orderOf T₀ ≤ orderOf g) := (rfl)

/-- Logical characterization of `PaperLib.Antiunitary.IsMinimalOrderOutside`. -/
theorem isMinimalOrderOutside_iff (H : Subgroup G) (T₀ : G) :
    IsMinimalOrderOutside H T₀ ↔
      T₀ ∉ H ∧ IsOfFinOrder T₀ ∧ ∀ g ∉ H, IsOfFinOrder g → orderOf T₀ ≤ orderOf g := Iff.rfl

/-- In a finite group, `IsMinimalOrderOutside H T₀` simplifies to `T₀ ∉ H` together with
`∀ g ∉ H, orderOf T₀ ≤ orderOf g`. -/
theorem isMinimalOrderOutside_iff_of_finite [Finite G] (H : Subgroup G) (T₀ : G) :
    IsMinimalOrderOutside H T₀ ↔ T₀ ∉ H ∧ ∀ g ∉ H, orderOf T₀ ≤ orderOf g := by
  simp [isMinimalOrderOutside_def, isOfFinOrder_of_finite]

/-- A minimal-order outside element does not belong to `H`. -/
theorem IsMinimalOrderOutside.notMem {H : Subgroup G} {T₀ : G}
    (h : IsMinimalOrderOutside H T₀) : T₀ ∉ H := h.1

/-- A minimal-order outside element has finite order. -/
theorem IsMinimalOrderOutside.isOfFinOrder {H : Subgroup G} {T₀ : G}
    (h : IsMinimalOrderOutside H T₀) : IsOfFinOrder T₀ := h.2.1

/-- A minimal-order outside element minimizes `orderOf` among finite-order elements outside `H`. -/
theorem IsMinimalOrderOutside.orderOf_le {H : Subgroup G} {T₀ : G}
    (h : IsMinimalOrderOutside H T₀) {g : G} (hg : g ∉ H) (hfin : IsOfFinOrder g) :
    orderOf T₀ ≤ orderOf g := h.2.2 g hg hfin

/-- **Existence of a minimal-order outside element**: in any finite group `G` with a subgroup `H`
of index `2`, there exists `T₀ : G` satisfying `IsMinimalOrderOutside H T₀`. -/
theorem exists_isMinimalOrderOutside_of_finite [Finite G] {H : Subgroup G} (hH : H.index = 2) :
    ∃ T₀ : G, IsMinimalOrderOutside H T₀ := by
  classical
  obtain ⟨g₀, hg₀, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hH
  have hex : ∃ n : ℕ, ∃ g ∉ H, orderOf g = n := ⟨orderOf g₀, g₀, hg₀, rfl⟩
  obtain ⟨T₀, hT₀, hm⟩ := Nat.find_spec hex
  refine ⟨T₀, (isMinimalOrderOutside_iff_of_finite H T₀).mpr ⟨hT₀, fun g hg ↦ ?_⟩⟩
  rw [hm]
  exact Nat.find_min' hex ⟨g, hg, rfl⟩

/-- **Minimal-order elements outside `H` have order `2 ^ n` (`1 ≤ n`)**: for any index-`2`
subgroup `H` and any `T₀` with `IsMinimalOrderOutside H T₀`, `orderOf T₀ = 2 ^ n` with `1 ≤ n`. -/
theorem orderOf_eq_two_pow_of_isMinimalOrderOutside {H : Subgroup G} (hH : H.index = 2)
    {T₀ : G} (hT₀ : IsMinimalOrderOutside H T₀) : ∃ n : ℕ, 1 ≤ n ∧ orderOf T₀ = 2 ^ n := by
  have hm_pos : 0 < orderOf T₀ := hT₀.isOfFinOrder.orderOf_pos
  have hm_ne : orderOf T₀ ≠ 0 := hm_pos.ne'
  have hdvd2 : 2 ∣ orderOf T₀ := two_dvd_orderOf_of_notMem hH hT₀.notMem
  let n := (orderOf T₀).factorization 2
  let d := ordCompl[2] (orderOf T₀)
  have hfact : 2 ^ n * d = orderOf T₀ := Nat.ordProj_mul_ordCompl_eq_self (orderOf T₀) 2
  have hn_pos : 1 ≤ n := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm_ne hdvd2
  have hd_pos : 0 < d := Nat.ordCompl_pos 2 hm_ne
  have hd_not_dvd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two hm_ne
  have hd_odd : Odd d := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd_not_dvd)
  have hTd_notMem : T₀ ^ d ∉ H := pow_notMem_of_odd hH hT₀.notMem hd_odd
  have hTd_fin : IsOfFinOrder (T₀ ^ d) := hT₀.isOfFinOrder.pow
  have hTd_ord : orderOf (T₀ ^ d) = 2 ^ n := by
    rw [hT₀.isOfFinOrder.orderOf_pow]
    have hd_dvd : d ∣ orderOf T₀ := ⟨2 ^ n, by rw [mul_comm, hfact]⟩
    rw [Nat.gcd_eq_right hd_dvd, ← hfact, Nat.mul_div_cancel _ hd_pos]
  have hle : orderOf T₀ ≤ 2 ^ n := hTd_ord ▸ hT₀.orderOf_le hTd_notMem hTd_fin
  have hge : 2 ^ n ≤ orderOf T₀ := hfact ▸ Nat.le_mul_of_pos_right _ hd_pos
  exact ⟨n, hn_pos, le_antisymm hle hge⟩

/-- `IsTypeI H` holds if and only if there exists an element `T₀ ∉ H` of order `2`. -/
theorem isTypeI_iff_exists_orderOf_eq_two (H : Subgroup G) :
    IsTypeI H ↔ ∃ T₀ ∉ H, orderOf T₀ = 2 := by
  refine ⟨?_, fun ⟨T₀, hT₀, hord⟩ ↦ ⟨T₀, hT₀, by rw [← hord, pow_orderOf_eq_one]⟩⟩
  rintro ⟨T₀, hT₀, hsq⟩
  have hne : T₀ ≠ 1 := fun h ↦ hT₀ (h ▸ H.one_mem)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨T₀, hT₀, orderOf_eq_prime hsq hne⟩

/-- Given a minimal-order element `T₀` outside an index-`2` subgroup `H`, `IsTypeI H` holds if
and only if `orderOf T₀ = 2`. -/
theorem isTypeI_iff_isMinimalOrderOutside_orderOf_eq_two {H : Subgroup G} (hH : H.index = 2)
    {T₀ : G} (hT₀ : IsMinimalOrderOutside H T₀) : IsTypeI H ↔ orderOf T₀ = 2 := by
  refine ⟨fun hI ↦ ?_, fun hord ↦ (isTypeI_iff_exists_orderOf_eq_two H).mpr ⟨T₀, hT₀.notMem, hord⟩⟩
  obtain ⟨T₁, hT₁, hord₁⟩ := (isTypeI_iff_exists_orderOf_eq_two H).mp hI
  have hfin₁ : IsOfFinOrder T₁ := orderOf_pos_iff.mp (by omega)
  have hle : orderOf T₀ ≤ 2 := hord₁ ▸ hT₀.orderOf_le hT₁ hfin₁
  have hge : 2 ≤ orderOf T₀ :=
    Nat.le_of_dvd hT₀.isOfFinOrder.orderOf_pos (two_dvd_orderOf_of_notMem hH hT₀.notMem)
  omega

/-- Given a minimal-order element `T₀` outside an index-`2` subgroup `H`, `IsTypeII H` holds if
and only if `4 ≤ orderOf T₀`. -/
theorem isTypeII_iff_isMinimalOrderOutside_four_le_orderOf {H : Subgroup G} (hH : H.index = 2)
    {T₀ : G} (hT₀ : IsMinimalOrderOutside H T₀) : IsTypeII H ↔ 4 ≤ orderOf T₀ := by
  rw [isTypeII_iff, and_iff_right hH, isTypeI_iff_isMinimalOrderOutside_orderOf_eq_two hH hT₀]
  obtain ⟨n, hn, hord⟩ := orderOf_eq_two_pow_of_isMinimalOrderOutside hH hT₀
  rw [hord]
  constructor
  · intro hne
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1; simp at hne
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
  · intro h4 h2; omega

/-- In a finite group `G` with an index-`2` subgroup `H`, `IsTypeII H` holds if and only if every
element outside `H` has order at least `4`. -/
theorem isTypeII_iff_forall_four_le_orderOf [Finite G] {H : Subgroup G} (hH : H.index = 2) :
    IsTypeII H ↔ ∀ g ∉ H, 4 ≤ orderOf g := by
  rw [isTypeII_iff, and_iff_right hH]
  refine ⟨fun hnot g hg ↦ ?_, fun h4 hI ↦ ?_⟩
  · have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
    have hne2 : orderOf g ≠ 2 := fun h2 ↦
      hnot ((isTypeI_iff_exists_orderOf_eq_two H).mpr ⟨g, hg, h2⟩)
    obtain ⟨k, hk⟩ := two_dvd_orderOf_of_notMem hH hg
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
    have hk_ne1 : k ≠ 1 := fun hk1 ↦ by rw [hk1, mul_one] at hk; exact hne2 hk
    omega
  · obtain ⟨T₀, hT₀, hord⟩ := (isTypeI_iff_exists_orderOf_eq_two H).mp hI
    have hle := h4 T₀ hT₀
    omega

end TypeClassification

/-! ### Section 3: Anti-unitary Twisted Factor Sets (`IsAntiunitaryFactorSet`) -/

section AntiunitaryFactorSet

/-- Mixin predicate for a **normalized anti-unitary $U(1)$-valued $2$-cocycle (factor set)**
$\alpha : G \times G \to \mathrm{Circle}$ relative to a subgroup $H \le G$. It satisfies the
$\mathbb{Z}/2$-twisted $2$-cocycle identity
$$\alpha(g_1 g_2, g_3)\, \alpha(g_1, g_2)
  = \mathrm{circleAction}\ H\ g_1\ (\alpha(g_2, g_3))\, \alpha(g_1, g_2 g_3)$$
and normalization $\alpha(1, g) = 1$.

Note: associativity of $\hat{g}_1 \hat{g}_2 \hat{g}_3$ requires $\sigma_{g_1}(\alpha(g_2, g_3))$
(complex conjugation when $g_1 \notin H$, identity when $g_1 \in H$). -/
class IsAntiunitaryFactorSet {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) : Prop where
  /-- Twisted $2$-cocycle identity incorporating complex conjugation for $g_1 \notin H$. -/
  cocycle (g₁ g₂ g₃ : G) :
    α (g₁ * g₂) g₃ * α g₁ g₂ = circleAction H g₁ (α g₂ g₃) * α g₁ (g₂ * g₃)
  /-- Left normalization condition $\alpha(1, g) = 1$. -/
  one_left (g : G) : α 1 g = 1

namespace IsAntiunitaryFactorSet

variable {G : Type*} [Group G] {H : Subgroup G}

/-- Right normalization $\alpha(g, 1) = 1$, deduced from `cocycle g 1 1` and `one_left`. -/
theorem one_right (α : G → G → Circle) [IsAntiunitaryFactorSet H α] (g : G) : α g 1 = 1 := by
  have hc := cocycle (H := H) (α := α) g 1 1
  simp only [mul_one, one_left (H := H) (α := α), circleAction_one_right, one_mul] at hc
  exact mul_eq_right.mp hc

/-- The trivial factor set `(1 : G → G → Circle)` is an anti-unitary factor set. -/
instance trivial : IsAntiunitaryFactorSet H (1 : G → G → Circle) where
  cocycle _ _ _ := by simp
  one_left _ := rfl

/-- The pointwise product of two anti-unitary factor sets is an anti-unitary factor set. -/
instance mul (α β : G → G → Circle) [IsAntiunitaryFactorSet H α] [IsAntiunitaryFactorSet H β] :
    IsAntiunitaryFactorSet H (α * β) where
  cocycle g₁ g₂ g₃ := by
    have hα := cocycle (H := H) (α := α) g₁ g₂ g₃
    have hβ := cocycle (H := H) (α := β) g₁ g₂ g₃
    simp only [Pi.mul_apply, circleAction_mul_val]
    calc (α (g₁ * g₂) g₃ * β (g₁ * g₂) g₃) * (α g₁ g₂ * β g₁ g₂)
        = (α (g₁ * g₂) g₃ * α g₁ g₂) * (β (g₁ * g₂) g₃ * β g₁ g₂) := by ac_rfl
      _ = (circleAction H g₁ (α g₂ g₃) * α g₁ (g₂ * g₃)) *
            (circleAction H g₁ (β g₂ g₃) * β g₁ (g₂ * g₃)) := by rw [hα, hβ]
      _ = (circleAction H g₁ (α g₂ g₃) * circleAction H g₁ (β g₂ g₃)) *
            (α g₁ (g₂ * g₃) * β g₁ (g₂ * g₃)) := by ac_rfl
  one_left g := by simp [one_left (H := H)]

/-- The pointwise inverse of an anti-unitary factor set is an anti-unitary factor set. -/
instance inv (α : G → G → Circle) [IsAntiunitaryFactorSet H α] :
    IsAntiunitaryFactorSet H α⁻¹ where
  cocycle g₁ g₂ g₃ := by
    have hα := cocycle (H := H) (α := α) g₁ g₂ g₃
    simp only [Pi.inv_apply, circleAction_inv, ← mul_inv, hα]
  one_left g := by simp [one_left (H := H)]

/-- Twisted inverse symmetry: $\alpha(g, g^{-1}) = \sigma_g(\alpha(g^{-1}, g))$, i.e.
$\alpha(g, g^{-1}) = \overline{\alpha(g^{-1}, g)}$ when $g \notin H$ and
$\alpha(g, g^{-1}) = \alpha(g^{-1}, g)$ when $g \in H$. -/
theorem apply_inv_eq_inv_apply (α : G → G → Circle) [IsAntiunitaryFactorSet H α] (g : G) :
    α g g⁻¹ = circleAction H g (α g⁻¹ g) := by
  have hc := cocycle (H := H) (α := α) g g⁻¹ g
  rwa [mul_inv_cancel, inv_mul_cancel, one_left (H := H) (α := α), one_right (H := H) α,
    one_mul, mul_one] at hc

/-- Untwisted $2$-cocycle identity whenever the leftmost argument lies in the unitary
subgroup `H`. -/
theorem cocycle_of_mem (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    {h₁ : G} (hh₁ : h₁ ∈ H) (h₂ h₃ : G) :
    α (h₁ * h₂) h₃ * α h₁ h₂ = α h₂ h₃ * α h₁ (h₂ * h₃) := by
  have hc := cocycle (H := H) (α := α) h₁ h₂ h₃
  rwa [circleAction_of_mem H hh₁] at hc

/-- **Restriction to the unitary subgroup**: restricting an anti-unitary factor set $\alpha$ to
$H$ (embedded into $\mathbb{C}^\times$ via `Circle.toUnits`) yields an ordinary
`TauCeti.IsFactorSet`. -/
theorem cocycle_unitary (α : G → G → Circle) [IsAntiunitaryFactorSet H α] :
    TauCeti.IsFactorSet (fun h₁ h₂ : H ↦ Circle.toUnits (α h₁ h₂)) where
  cocycle h₁ h₂ h₃ := by
    have hc := cocycle_of_mem (H := H) α h₁.2 h₂ h₃
    simpa only [map_mul, Subgroup.coe_mul] using congrArg Circle.toUnits hc
  one_left h := by
    change Circle.toUnits (α ((1 : H) : G) (h : G)) = 1
    simp [one_left (H := H) (α := α)]

/-- **Square-conjugation cocycle identity** for any anti-unitary element `g ∉ H`:
$\alpha(g^2, g)\,\alpha(g, g) = \alpha(g, g)^{-1}\,\alpha(g, g^2)$. -/
theorem antiunitary_sq_conj (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    {g : G} (hg : g ∉ H) :
    α (g ^ 2) g * α g g = (α g g)⁻¹ * α g (g ^ 2) := by
  have hc := cocycle (H := H) (α := α) g g g
  rwa [← pow_two, circleAction_of_notMem H hg] at hc

/-- Equivalent squared form of `antiunitary_sq_conj`:
$\alpha(g, g)^2 = \alpha(g, g^2)\, \alpha(g^2, g)^{-1}$ for $g \notin H$. -/
theorem sq_apply_self_eq (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    {g : G} (hg : g ∉ H) :
    (α g g) ^ 2 = α g (g ^ 2) * (α (g ^ 2) g)⁻¹ := by
  have h := antiunitary_sq_conj (H := H) α hg
  rw [pow_two]
  exact eq_mul_inv_of_mul_eq (by
    calc α g g * α g g * α (g ^ 2) g
        = α g g * (α (g ^ 2) g * α g g) := by ac_rfl
      _ = α g g * ((α g g)⁻¹ * α g (g ^ 2)) := by rw [h]
      _ = α g (g ^ 2) := by simp)

/-- In Type I (when `g ∉ H` and `g ^ 2 = 1`), the Frobenius--Schur sign $\alpha(g, g)$ satisfies
$\alpha(g, g)^2 = 1$, i.e. $\alpha(g, g) = \pm 1$. -/
theorem sq_apply_self_eq_one_of_sq_eq_one (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    {g : G} (hg : g ∉ H) (hsq : g ^ 2 = 1) : (α g g) ^ 2 = 1 := by
  rw [sq_apply_self_eq (H := H) α hg, hsq, one_left (H := H) (α := α), one_right (H := H) α,
    inv_one, mul_one]

/-- **Conjugation cocycle identity for `T₀ * h`**: when `H.index = 2`, `T₀ ∉ H`, and `h ∈ H`,
$$\alpha(T_0, h)\,\alpha(T_0 h, T_0)\,\alpha(T_0^2 \cdot \mathrm{conjElement}\ T_0\ h, h)
  = \alpha(T_0 h, T_0 h).$$ -/
theorem conj_relation (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    (hH : H.index = 2) {T₀ h : G} (hT₀ : T₀ ∉ H) (hh : h ∈ H) :
    α T₀ h * α (T₀ * h) T₀ * α (T₀ ^ 2 * conjElement T₀ h) h = α (T₀ * h) (T₀ * h) := by
  have hTh_notMem : T₀ * h ∉ H := notMem_mul_of_notMem_of_mem hH hT₀ hh
  have hc := cocycle (H := H) (α := α) (T₀ * h) T₀ h
  rw [circleAction_of_notMem H hTh_notMem] at hc
  have hgroup : T₀ * h * T₀ = T₀ ^ 2 * conjElement T₀ h := by
    simp only [conjElement_def, pow_two]; group
  rw [hgroup] at hc
  calc α T₀ h * α (T₀ * h) T₀ * α (T₀ ^ 2 * conjElement T₀ h) h
      = α T₀ h * (α (T₀ ^ 2 * conjElement T₀ h) h * α (T₀ * h) T₀) := by ac_rfl
    _ = α T₀ h * ((α T₀ h)⁻¹ * α (T₀ * h) (T₀ * h)) := by rw [hc]
    _ = α (T₀ * h) (T₀ * h) := by simp

/-- Type-I specialization of `conj_relation` when `T₀ ^ 2 = 1`:
$\alpha(T_0, h)\,\alpha(T_0 h, T_0)\,\alpha(\mathrm{conjElement}\ T_0\ h, h)
= \alpha(T_0 h, T_0 h)$. -/
theorem conj_relation_of_sq_eq_one (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    (hH : H.index = 2) {T₀ h : G} (hT₀ : T₀ ∉ H) (hh : h ∈ H) (hsq : T₀ ^ 2 = 1) :
    α T₀ h * α (T₀ * h) T₀ * α (conjElement T₀ h) h = α (T₀ * h) (T₀ * h) := by
  simpa [hsq] using conj_relation (H := H) α hH hT₀ hh

/-- Twisted conjugation relation for `conjElement T₀ h = T₀⁻¹ * h * T₀` with `T₀ ∉ H`:
$\alpha(T_0^{-1}, h)\,\alpha(T_0^{-1} h, T_0)\,\alpha(h, T_0)
  = \alpha(T_0, \mathrm{conjElement}\ T_0\ h)\,\alpha(T_0^{-1}, T_0)$. -/
theorem conjElement_cocycle (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    {T₀ : G} (hT₀ : T₀ ∉ H) (h : G) :
    α T₀⁻¹ h * α (T₀⁻¹ * h) T₀ * α h T₀ = α T₀ (conjElement T₀ h) * α T₀⁻¹ T₀ := by
  have hc₁ := cocycle (H := H) (α := α) T₀ T₀⁻¹ (h * T₀)
  rw [mul_inv_cancel, one_left (H := H) (α := α), circleAction_of_notMem H hT₀,
    show T₀⁻¹ * (h * T₀) = conjElement T₀ h by simp [conjElement_def, mul_assoc]] at hc₁
  have hT₀inv : T₀⁻¹ ∉ H := fun hmem ↦ hT₀ (by simpa using H.inv_mem hmem)
  have hc₂ := cocycle (H := H) (α := α) T₀⁻¹ h T₀
  rw [circleAction_of_notMem H hT₀inv] at hc₂
  have hinv_rel : α T₀ T₀⁻¹ = (α T₀⁻¹ T₀)⁻¹ := by
    simpa [circleAction_of_notMem H hT₀] using apply_inv_eq_inv_apply (H := H) α T₀
  have hT₀_inv_hT₀ : α T₀⁻¹ (h * T₀) = α T₀ (conjElement T₀ h) * α T₀⁻¹ T₀ := by
    rw [one_mul, hinv_rel] at hc₁
    calc α T₀⁻¹ (h * T₀)
        = α T₀⁻¹ (h * T₀) * ((α T₀⁻¹ T₀)⁻¹ * α T₀⁻¹ T₀) := by simp
      _ = α T₀⁻¹ (h * T₀) * (((α T₀⁻¹ (h * T₀))⁻¹ * α T₀ (conjElement T₀ h)) * α T₀⁻¹ T₀) := by
            rw [← hc₁]
      _ = α T₀ (conjElement T₀ h) * α T₀⁻¹ T₀ := by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  calc α T₀⁻¹ h * α (T₀⁻¹ * h) T₀ * α h T₀
      = (α (T₀⁻¹ * h) T₀ * α T₀⁻¹ h) * α h T₀ := by ac_rfl
    _ = ((α h T₀)⁻¹ * α T₀⁻¹ (h * T₀)) * α h T₀ := by rw [hc₂]
    _ = α T₀⁻¹ (h * T₀) := by simp
    _ = α T₀ (conjElement T₀ h) * α T₀⁻¹ T₀ := hT₀_inv_hT₀

/-- Trace cocycle identity relating the twisted conjugate $h' = T_0 h T_0^{-1}$ to $(h T_0)^2$. -/
theorem conj_sq_cocycle (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    (hH : H.index = 2) {T₀ h : G} (hT₀ : T₀ ∉ H) (hh : h ∈ H) :
    α T₀ T₀ * α T₀ h * (α (T₀ * h * T₀⁻¹) T₀)⁻¹ *
      α h (T₀ * h * T₀⁻¹) * α (h * (T₀ * h * T₀⁻¹)) (T₀ ^ 2) =
      α (h * T₀) (h * T₀) := by
  let h' := T₀ * h * T₀⁻¹
  have hh' : h' ∈ H := by
    have heq : h' = conjElement T₀⁻¹ h := by simp [h', conjElement_def, mul_assoc]
    rw [heq, conjElement_mem_iff hH]; exact hh
  have hh_hh' : h * h' ∈ H := H.mul_mem hh hh'
  have hhT₀ : h * T₀ ∉ H := mul_notMem_of_mem_of_notMem hH hh hT₀
  have h1 : α (h * h') T₀ * α h h' * (α h' T₀)⁻¹ = α h (T₀ * h) := by
    have hc := cocycle_of_mem (H := H) α hh h' T₀
    have hmul : h' * T₀ = T₀ * h := by simp [h', mul_assoc]
    rw [hmul] at hc; rw [hc]; simp [mul_assoc]
  have h2 : α (h * T₀ * h) T₀ * α (h * h') T₀ = α T₀ T₀ * α (h * h') (T₀ ^ 2) := by
    have hc := cocycle_of_mem (H := H) α hh_hh' T₀ T₀
    have hgroup : h * h' * T₀ = h * T₀ * h := by simp [h', mul_assoc]
    rwa [hgroup, ← pow_two] at hc
  have h3 : α (h * T₀) h * α h T₀ = α T₀ h * α h (T₀ * h) :=
    cocycle_of_mem (H := H) α hh T₀ h
  have h4 : α (h * T₀ * h) T₀ * α (h * T₀) h * α h T₀ = α (h * T₀) (h * T₀) := by
    have hc := cocycle (H := H) (α := α) (h * T₀) h T₀
    rw [circleAction_of_notMem H hhT₀] at hc
    simpa [mul_assoc] using congrArg (fun z ↦ z * α h T₀) hc
  calc α T₀ T₀ * α T₀ h * (α h' T₀)⁻¹ * α h h' * α (h * h') (T₀ ^ 2)
      = α T₀ h * (α T₀ T₀ * α (h * h') (T₀ ^ 2)) * (α h' T₀)⁻¹ * α h h' := by ac_rfl
    _ = α T₀ h * (α (h * T₀ * h) T₀ * α (h * h') T₀) * (α h' T₀)⁻¹ * α h h' := by rw [← h2]
    _ = α (h * T₀ * h) T₀ * α T₀ h * (α (h * h') T₀ * α h h' * (α h' T₀)⁻¹) := by ac_rfl
    _ = α (h * T₀ * h) T₀ * (α T₀ h * α h (T₀ * h)) := by rw [h1]; ac_rfl
    _ = α (h * T₀ * h) T₀ * (α (h * T₀) h * α h T₀) := by rw [← h3]
    _ = α (h * T₀ * h) T₀ * α (h * T₀) h * α h T₀ := by ac_rfl
    _ = α (h * T₀) (h * T₀) := h4

end IsAntiunitaryFactorSet

/-- The **twisted $2$-coboundary** associated to a normalized gauge function `c : G → Circle`:
$(\delta_{\mathrm{tw}} c)(g_1, g_2) = c(g_1)\,\sigma_{g_1}(c(g_2))\,c(g_1 g_2)^{-1}$. -/
noncomputable def antiunitaryCoboundary {G : Type*} [Group G] (H : Subgroup G)
    (c : G → Circle) (g₁ g₂ : G) : Circle :=
  c g₁ * circleAction H g₁ (c g₂) * (c (g₁ * g₂))⁻¹

/-- Definitional expansion of `PaperLib.Antiunitary.antiunitaryCoboundary`. -/
theorem antiunitaryCoboundary_def {G : Type*} [Group G] (H : Subgroup G)
    (c : G → Circle) (g₁ g₂ : G) :
    antiunitaryCoboundary H c g₁ g₂ = c g₁ * circleAction H g₁ (c g₂) * (c (g₁ * g₂))⁻¹ := (rfl)

/-- The twisted coboundary of the constant function `1` is identically `1`. -/
@[simp]
theorem antiunitaryCoboundary_one {G : Type*} [Group G] (H : Subgroup G) :
    antiunitaryCoboundary H (1 : G → Circle) = 1 := by
  ext g₁ g₂; simp [antiunitaryCoboundary_def]

/-- Twisted coboundaries are multiplicative in the gauge function `c`. -/
theorem antiunitaryCoboundary_mul {G : Type*} [Group G] (H : Subgroup G)
    (c₁ c₂ : G → Circle) (g₁ g₂ : G) :
    antiunitaryCoboundary H (c₁ * c₂) g₁ g₂ =
      antiunitaryCoboundary H c₁ g₁ g₂ * antiunitaryCoboundary H c₂ g₁ g₂ := by
  simp only [antiunitaryCoboundary_def, Pi.mul_apply, circleAction_mul_val, mul_inv]
  ac_rfl

/-- Twisted coboundaries commute with inversion of the gauge function `c`. -/
theorem antiunitaryCoboundary_inv {G : Type*} [Group G] (H : Subgroup G)
    (c : G → Circle) (g₁ g₂ : G) :
    antiunitaryCoboundary H c⁻¹ g₁ g₂ = (antiunitaryCoboundary H c g₁ g₂)⁻¹ := by
  simp only [antiunitaryCoboundary_def, Pi.inv_apply, circleAction_inv, mul_inv, inv_inv]

/-- Gauge transformation formula on the diagonal `(u, u)` for an anti-unitary element `u ∉ H`:
the factor `c u` cancels against `circleAction H u (c u) = (c u)⁻¹`, leaving `(c (u ^ 2))⁻¹`. -/
theorem antiunitaryCoboundary_self_of_notMem {G : Type*} [Group G] (H : Subgroup G)
    (c : G → Circle) {u : G} (hu : u ∉ H) :
    antiunitaryCoboundary H c u u = (c (u ^ 2))⁻¹ := by
  rw [antiunitaryCoboundary_def, circleAction_of_notMem H hu, mul_inv_cancel, one_mul, pow_two]

/-- Every normalized twisted coboundary (`c 1 = 1`) for an index-`2` subgroup `H` is an
`IsAntiunitaryFactorSet`. -/
theorem isAntiunitaryFactorSet_antiunitaryCoboundary {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) (c : G → Circle) (hc : c 1 = 1) :
    IsAntiunitaryFactorSet H (antiunitaryCoboundary H c) where
  cocycle g₁ g₂ g₃ := by
    simp only [antiunitaryCoboundary_def, circleAction_mul_val, circleAction_inv]
    rw [← circleAction_mul hH g₁ g₂ (c g₃), mul_assoc g₁ g₂ g₃]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  one_left g := by simp [antiunitaryCoboundary_def, hc]

/-- **Gauge rescaling invariance**: rescaling an anti-unitary factor set `α` by a normalized
twisted coboundary (`c 1 = 1`) when `H.index = 2` yields an anti-unitary factor set. -/
theorem IsAntiunitaryFactorSet.rescale {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) (α : G → G → Circle) [IsAntiunitaryFactorSet H α]
    (c : G → Circle) (hc : c 1 = 1) :
    IsAntiunitaryFactorSet H
      (fun g₁ g₂ ↦ c g₁ * circleAction H g₁ (c g₂) * (c (g₁ * g₂))⁻¹ * α g₁ g₂) := by
  have : IsAntiunitaryFactorSet H (antiunitaryCoboundary H c) :=
    isAntiunitaryFactorSet_antiunitaryCoboundary hH c hc
  exact IsAntiunitaryFactorSet.mul (antiunitaryCoboundary H c) α

/-- Diagonal invariance of the Frobenius--Schur sign under gauge rescaling when `u ∉ H` and
`u ^ 2 = 1`. -/
theorem rescale_self_eq_of_sq_eq_one {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) (c : G → Circle) (hc : c 1 = 1) {u : G}
    (hu : u ∉ H) (hsq : u ^ 2 = 1) :
    c u * circleAction H u (c u) * (c (u * u))⁻¹ * α u u = α u u := by
  change antiunitaryCoboundary H c u u * α u u = α u u
  rw [antiunitaryCoboundary_self_of_notMem H c hu, hsq, hc, inv_one, one_mul]

/-- Predicate asserting that `α : G → G → Circle` is a normalized twisted `2`-coboundary for `H`. -/
def IsAntiunitaryCoboundary {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) : Prop :=
  ∃ c : G → Circle, c 1 = 1 ∧ ∀ g₁ g₂ : G, α g₁ g₂ = antiunitaryCoboundary H c g₁ g₂

/-- Definitional expansion of `PaperLib.Antiunitary.IsAntiunitaryCoboundary`. -/
theorem isAntiunitaryCoboundary_def {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) :
    IsAntiunitaryCoboundary H α =
      (∃ c : G → Circle, c 1 = 1 ∧ ∀ g₁ g₂ : G, α g₁ g₂ = antiunitaryCoboundary H c g₁ g₂) :=
  (rfl)

/-- Logical characterization of `PaperLib.Antiunitary.IsAntiunitaryCoboundary`. -/
theorem isAntiunitaryCoboundary_iff {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) :
    IsAntiunitaryCoboundary H α ↔
      ∃ c : G → Circle, c 1 = 1 ∧ ∀ g₁ g₂ : G, α g₁ g₂ = antiunitaryCoboundary H c g₁ g₂ :=
  Iff.rfl

/-- Two factor sets `α, β : G → G → Circle` are **anti-unitarily cohomologous** if they differ by
a normalized twisted `2`-coboundary `antiunitaryCoboundary H c` (`c 1 = 1`). -/
def AntiunitaryCohomologous {G : Type*} [Group G] (H : Subgroup G)
    (α β : G → G → Circle) : Prop :=
  ∃ c : G → Circle, c 1 = 1 ∧ ∀ g₁ g₂ : G, β g₁ g₂ = antiunitaryCoboundary H c g₁ g₂ * α g₁ g₂

/-- Definitional expansion of `PaperLib.Antiunitary.AntiunitaryCohomologous`. -/
theorem antiunitaryCohomologous_def {G : Type*} [Group G] (H : Subgroup G)
    (α β : G → G → Circle) :
    AntiunitaryCohomologous H α β =
      (∃ c : G → Circle, c 1 = 1 ∧
        ∀ g₁ g₂ : G, β g₁ g₂ = antiunitaryCoboundary H c g₁ g₂ * α g₁ g₂) := (rfl)

/-- Logical characterization of `PaperLib.Antiunitary.AntiunitaryCohomologous`. -/
theorem antiunitaryCohomologous_iff {G : Type*} [Group G] (H : Subgroup G)
    (α β : G → G → Circle) :
    AntiunitaryCohomologous H α β ↔
      ∃ c : G → Circle, c 1 = 1 ∧
        ∀ g₁ g₂ : G, β g₁ g₂ = antiunitaryCoboundary H c g₁ g₂ * α g₁ g₂ := Iff.rfl

/-- Reflexivity of `AntiunitaryCohomologous`. -/
theorem antiunitaryCohomologous_refl {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) : AntiunitaryCohomologous H α α := ⟨1, rfl, fun g₁ g₂ ↦ by simp⟩

/-- Symmetry of `AntiunitaryCohomologous`. -/
theorem antiunitaryCohomologous_symm {G : Type*} [Group G] (H : Subgroup G)
    {α β : G → G → Circle} (h : AntiunitaryCohomologous H α β) :
    AntiunitaryCohomologous H β α := by
  obtain ⟨c, hc1, hc⟩ := h
  refine ⟨c⁻¹, by simp [hc1], fun g₁ g₂ ↦ ?_⟩
  rw [antiunitaryCoboundary_inv, hc g₁ g₂, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Transitivity of `AntiunitaryCohomologous`. -/
theorem antiunitaryCohomologous_trans {G : Type*} [Group G] (H : Subgroup G)
    {α β γ : G → G → Circle}
    (h₁ : AntiunitaryCohomologous H α β) (h₂ : AntiunitaryCohomologous H β γ) :
    AntiunitaryCohomologous H α γ := by
  obtain ⟨c₁, hc₁1, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂1, hc₂⟩ := h₂
  refine ⟨c₂ * c₁, by simp [hc₁1, hc₂1], fun g₁ g₂ ↦ ?_⟩
  rw [antiunitaryCoboundary_mul, hc₂ g₁ g₂, hc₁ g₁ g₂, mul_assoc]

/-- `AntiunitaryCohomologous H` is an equivalence relation on `G → G → Circle`. -/
theorem antiunitaryCohomologous_equivalence {G : Type*} [Group G] (H : Subgroup G) :
    Equivalence (AntiunitaryCohomologous H) :=
  ⟨antiunitaryCohomologous_refl H,
    fun h ↦ antiunitaryCohomologous_symm H h,
    fun h₁ h₂ ↦ antiunitaryCohomologous_trans H h₁ h₂⟩

/-- Being anti-unitarily cohomologous to `1` is equivalent to being a twisted coboundary. -/
@[simp]
theorem antiunitaryCohomologous_one_iff {G : Type*} [Group G] (H : Subgroup G)
    (α : G → G → Circle) :
    AntiunitaryCohomologous H 1 α ↔ IsAntiunitaryCoboundary H α := by
  simp [antiunitaryCohomologous_iff, isAntiunitaryCoboundary_iff]

/-- Two factor sets are anti-unitarily cohomologous iff their ratio `β * α⁻¹` is a coboundary. -/
theorem antiunitaryCohomologous_iff_isAntiunitaryCoboundary {G : Type*} [Group G] (H : Subgroup G)
    (α β : G → G → Circle) :
    AntiunitaryCohomologous H α β ↔ IsAntiunitaryCoboundary H (β * α⁻¹) := by
  refine ⟨fun ⟨c, hc1, hc⟩ ↦ ⟨c, hc1, fun g₁ g₂ ↦ ?_⟩,
    fun ⟨c, hc1, hc⟩ ↦ ⟨c, hc1, fun g₁ g₂ ↦ ?_⟩⟩
  · simp [hc g₁ g₂, mul_assoc]
  · have hmul := hc g₁ g₂
    simp only [Pi.mul_apply, Pi.inv_apply] at hmul
    rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]

/-- Any map cohomologous to an `IsAntiunitaryFactorSet` (when `H.index = 2`) is itself an
`IsAntiunitaryFactorSet`. -/
theorem IsAntiunitaryFactorSet.of_antiunitaryCohomologous {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {α β : G → G → Circle} [IsAntiunitaryFactorSet H α]
    (h : AntiunitaryCohomologous H α β) : IsAntiunitaryFactorSet H β := by
  obtain ⟨c, hc1, hc⟩ := h
  have hβ : β = fun g₁ g₂ ↦ c g₁ * circleAction H g₁ (c g₂) * (c (g₁ * g₂))⁻¹ * α g₁ g₂ :=
    funext fun g₁ ↦ funext fun g₂ ↦ hc g₁ g₂
  rw [hβ]
  exact IsAntiunitaryFactorSet.rescale hH α c hc1

end AntiunitaryFactorSet

/-! ### Section 4: Nontrivial Benchmarks & Concrete Examples -/

section Examples

/-! #### 4.1 Type-I Witness on `Multiplicative (ZMod 2)` with `H = ⊥` -/

/-- The trivial subgroup `⊥` of `Multiplicative (ZMod 2)` has index `2`. -/
theorem zmodTwoBot_index : (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 := by
  rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- `Multiplicative (ZMod 2)` with `H = ⊥` is an anti-unitary group. -/
instance instIsAntiunitaryGroupZModTwoBot :
    IsAntiunitaryGroup (Multiplicative (ZMod 2)) ⊥ := ⟨zmodTwoBot_index⟩

/-- The nontrivial element `Multiplicative.ofAdd (1 : ZMod 2)` has order `2`. -/
theorem orderOf_zmodTwoGen : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem zmodTwo_gen_notMem_bot :
    Multiplicative.ofAdd (1 : ZMod 2) ∉ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
  rw [Subgroup.mem_bot]; decide

/-- `(Multiplicative (ZMod 2), ⊥)` is a Type-I anti-unitary group. -/
theorem isTypeI_zmodTwoBot : IsTypeI (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
  ⟨Multiplicative.ofAdd 1, zmodTwo_gen_notMem_bot, by decide⟩

/-- `Multiplicative.ofAdd (1 : ZMod 2)` is a minimal-order outside element for `⊥`. -/
theorem isMinimalOrderOutside_zmodTwoBot :
    IsMinimalOrderOutside (⊥ : Subgroup (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1) := by
  rw [isMinimalOrderOutside_iff_of_finite]
  refine ⟨zmodTwo_gen_notMem_bot, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_bot] at hg
  have hg1 : g = Multiplicative.ofAdd 1 := by revert g hg; decide
  rw [hg1]

/-- The Kramers sign factor set on `(Multiplicative (ZMod 2), ⊥)`: equals `-1` at
`(ofAdd 1, ofAdd 1)` and `1` elsewhere. -/
noncomputable def typeINontrivialFactorSet (g₁ g₂ : Multiplicative (ZMod 2)) : Circle := by
  classical exact if g₁ = 1 ∨ g₂ = 1 then 1 else -1

/-- Definitional expansion of `PaperLib.Antiunitary.typeINontrivialFactorSet`. -/
theorem typeINontrivialFactorSet_def (g₁ g₂ : Multiplicative (ZMod 2)) :
    typeINontrivialFactorSet g₁ g₂ =
      (by classical exact if g₁ = 1 ∨ g₂ = 1 then 1 else -1) := (rfl)

/-- Value of `typeINontrivialFactorSet` when the left argument is `1`. -/
@[simp, grind =]
theorem typeINontrivialFactorSet_one_left (g : Multiplicative (ZMod 2)) :
    typeINontrivialFactorSet 1 g = 1 := by classical simp [typeINontrivialFactorSet_def]

/-- Value of `typeINontrivialFactorSet` when the right argument is `1`. -/
@[simp, grind =]
theorem typeINontrivialFactorSet_one_right (g : Multiplicative (ZMod 2)) :
    typeINontrivialFactorSet g 1 = 1 := by classical simp [typeINontrivialFactorSet_def]

/-- Value of `typeINontrivialFactorSet` at `(ofAdd 1, ofAdd 1)` is `-1`. -/
@[simp, grind =]
theorem typeINontrivialFactorSet_gen :
    typeINontrivialFactorSet (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
  classical
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [typeINontrivialFactorSet_def, hne]

private theorem zmodTwo_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide

private theorem zmodTwo_gen_mul_gen :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide

/-- `typeINontrivialFactorSet` is a genuine `IsAntiunitaryFactorSet` on
`(Multiplicative (ZMod 2), ⊥)`. -/
instance instIsAntiunitaryFactorSetTypeINontrivialFactorSet :
    IsAntiunitaryFactorSet (⊥ : Subgroup (Multiplicative (ZMod 2))) typeINontrivialFactorSet where
  cocycle g₁ g₂ g₃ := by
    rcases zmodTwo_cases g₁ with rfl | rfl <;>
    rcases zmodTwo_cases g₂ with rfl | rfl <;>
    rcases zmodTwo_cases g₃ with rfl | rfl <;>
    simp [zmodTwo_gen_mul_gen]
  one_left := typeINontrivialFactorSet_one_left

/-- `typeINontrivialFactorSet` is **not** a twisted coboundary: every coboundary evaluates to
`1` at `(ofAdd 1, ofAdd 1)`, whereas `typeINontrivialFactorSet` evaluates to `-1`. -/
theorem not_isAntiunitaryCoboundary_typeINontrivialFactorSet :
    ¬ IsAntiunitaryCoboundary (⊥ : Subgroup (Multiplicative (ZMod 2)))
      typeINontrivialFactorSet := by
  rintro ⟨c, hc1, hc⟩
  have hval := hc (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  rw [typeINontrivialFactorSet_gen,
    antiunitaryCoboundary_self_of_notMem _ c zmodTwo_gen_notMem_bot,
    show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 by decide, hc1, inv_one] at hval
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hval
  norm_num at hcoe

/-! #### 4.2 Type-II Witness on `Multiplicative (ZMod 4)` with `z4HalfSubgroup` -/

/-- The unique index-`2` subgroup of `Multiplicative (ZMod 4)`, generated by
`Multiplicative.ofAdd (2 : ZMod 4)`. -/
def z4HalfSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- Definitional expansion of `PaperLib.Antiunitary.z4HalfSubgroup`. -/
theorem z4HalfSubgroup_def :
    z4HalfSubgroup = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := (rfl)

/-- The generator `Multiplicative.ofAdd (2 : ZMod 4)` of `z4HalfSubgroup` has order `2`. -/
theorem orderOf_z4Half : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- `z4HalfSubgroup` has index `2` in `Multiplicative (ZMod 4)`. -/
theorem z4HalfSubgroup_index : z4HalfSubgroup.index = 2 := by
  have hcardH : Nat.card z4HalfSubgroup = 2 := by
    rw [z4HalfSubgroup_def, Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_z4Half]
  have hcardG : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hmul := Subgroup.card_mul_index z4HalfSubgroup
  rw [hcardH, hcardG] at hmul
  omega

/-- `(Multiplicative (ZMod 4), z4HalfSubgroup)` is an anti-unitary group. -/
instance instIsAntiunitaryGroupZ4HalfSubgroup :
    IsAntiunitaryGroup (Multiplicative (ZMod 4)) z4HalfSubgroup := ⟨z4HalfSubgroup_index⟩

/-- Membership characterization for `z4HalfSubgroup`: an element belongs to `z4HalfSubgroup` iff
it equals `1` or `Multiplicative.ofAdd 2`. -/
@[simp, grind =]
theorem mem_z4HalfSubgroup_iff (g : Multiplicative (ZMod 4)) :
    g ∈ z4HalfSubgroup ↔ g = 1 ∨ g = Multiplicative.ofAdd 2 := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [z4HalfSubgroup_def, Subgroup.mem_zpowers_iff] at hg
    obtain ⟨k, rfl⟩ := hg
    rw [← zpow_mod_orderOf, orderOf_z4Half]
    have hmod : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
    rcases hmod with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact z4HalfSubgroup.one_mem
    · rw [z4HalfSubgroup_def]; exact Subgroup.mem_zpowers _

private theorem z4_notMem_iff (g : Multiplicative (ZMod 4)) :
    g ∉ z4HalfSubgroup ↔ g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 3 := by
  rw [mem_z4HalfSubgroup_iff]; revert g; decide

private theorem orderOf_z4_of_pow_four {g : Multiplicative (ZMod 4)}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime h4 fun p hp hpd ↦ ?_
  have hp2 : p = 2 := by
    have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpd)
    exact ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp.ne_one
  subst hp2
  exact h2

/-- Every element outside `z4HalfSubgroup` in `Multiplicative (ZMod 4)` has order `4`. -/
theorem orderOf_z4_notMem {g : Multiplicative (ZMod 4)} (hg : g ∉ z4HalfSubgroup) :
    orderOf g = 4 := by
  rcases (z4_notMem_iff g).mp hg with rfl | rfl
  · exact orderOf_z4_of_pow_four (by decide) (by decide)
  · exact orderOf_z4_of_pow_four (by decide) (by decide)

/-- `(Multiplicative (ZMod 4), z4HalfSubgroup)` is a Type-II anti-unitary group. -/
theorem isTypeII_z4HalfSubgroup : IsTypeII z4HalfSubgroup :=
  (isTypeII_iff_forall_four_le_orderOf z4HalfSubgroup_index).mpr fun g hg ↦ by
    rw [orderOf_z4_notMem hg]

/-- The generator `Multiplicative.ofAdd (1 : ZMod 4)` is a minimal-order outside element for
`z4HalfSubgroup`. -/
theorem isMinimalOrderOutside_z4Gen :
    IsMinimalOrderOutside z4HalfSubgroup (Multiplicative.ofAdd 1) := by
  rw [isMinimalOrderOutside_iff_of_finite]
  have h1_notMem : Multiplicative.ofAdd (1 : ZMod 4) ∉ z4HalfSubgroup := by
    rw [mem_z4HalfSubgroup_iff]; decide
  refine ⟨h1_notMem, fun g hg ↦ ?_⟩
  rw [orderOf_z4_notMem h1_notMem, orderOf_z4_notMem hg]

/-- Explicit nontrivial twisted factor set on `(Multiplicative (ZMod 4), z4HalfSubgroup)`,
given by `(-1) ^ ⌊(a + b) / 4⌋` on `a, b ∈ {0, 1, 2, 3}`. -/
noncomputable def typeIINontrivialFactorSet (g₁ g₂ : Multiplicative (ZMod 4)) : Circle := by
  classical exact if 4 ≤ g₁.toAdd.val + g₂.toAdd.val then -1 else 1

/-- Definitional expansion of `PaperLib.Antiunitary.typeIINontrivialFactorSet`. -/
theorem typeIINontrivialFactorSet_def (g₁ g₂ : Multiplicative (ZMod 4)) :
    typeIINontrivialFactorSet g₁ g₂ =
      (by classical exact if 4 ≤ g₁.toAdd.val + g₂.toAdd.val then -1 else 1) := (rfl)

/-- Formula for `typeIINontrivialFactorSet` as a power of `-1 : Circle`. -/
theorem typeIINontrivialFactorSet_eq_neg_one_pow (g₁ g₂ : Multiplicative (ZMod 4)) :
    typeIINontrivialFactorSet g₁ g₂ = (-1 : Circle) ^ ((g₁.toAdd.val + g₂.toAdd.val) / 4) := by
  have h1 : g₁.toAdd.val < 4 := ZMod.val_lt g₁.toAdd
  have h2 : g₂.toAdd.val < 4 := ZMod.val_lt g₂.toAdd
  classical
  rw [typeIINontrivialFactorSet_def]
  split_ifs with hle
  · have hdiv : (g₁.toAdd.val + g₂.toAdd.val) / 4 = 1 := by omega
    simp [hdiv]
  · have hdiv : (g₁.toAdd.val + g₂.toAdd.val) / 4 = 0 := by omega
    simp [hdiv]

/-- `typeIINontrivialFactorSet` takes the value `1` at `(1, g)`. -/
@[simp, grind =]
theorem typeIINontrivialFactorSet_one_left (g : Multiplicative (ZMod 4)) :
    typeIINontrivialFactorSet 1 g = 1 := by
  have hlt : g.toAdd.val < 4 := ZMod.val_lt g.toAdd
  classical simp [typeIINontrivialFactorSet_def, Nat.not_le_of_lt hlt]

/-- `typeIINontrivialFactorSet` takes the value `1` at `(ofAdd 1, ofAdd 1)`. -/
@[simp, grind =]
theorem typeIINontrivialFactorSet_gen_gen :
    typeIINontrivialFactorSet (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 := by
  classical
  have hval : (1 : ZMod 4).val = 1 := rfl
  simp [typeIINontrivialFactorSet_def, hval]

/-- `typeIINontrivialFactorSet` takes the value `-1` at `(ofAdd 2, ofAdd 2)`. -/
@[simp, grind =]
theorem typeIINontrivialFactorSet_half_half :
    typeIINontrivialFactorSet (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2) = -1 := by
  classical
  have hval : (2 : ZMod 4).val = 2 := rfl
  simp [typeIINontrivialFactorSet_def, hval]

/-- `typeIINontrivialFactorSet` is an `IsAntiunitaryFactorSet` on
`(Multiplicative (ZMod 4), z4HalfSubgroup)`. -/
instance instIsAntiunitaryFactorSetTypeIINontrivialFactorSet :
    IsAntiunitaryFactorSet z4HalfSubgroup typeIINontrivialFactorSet where
  cocycle g₁ g₂ g₃ := by
    simp only [typeIINontrivialFactorSet_eq_neg_one_pow]
    have hinv_neg : circleAction z4HalfSubgroup g₁ ((-1 : Circle) ^
        ((g₂.toAdd.val + g₃.toAdd.val) / 4)) =
        (-1 : Circle) ^ ((g₂.toAdd.val + g₃.toAdd.val) / 4) := by
      rw [circleAction_pow]
      classical by_cases hg₁ : g₁ ∈ z4HalfSubgroup <;> simp [hg₁]
    rw [hinv_neg, ← pow_add, ← pow_add]
    have _ha : g₁.toAdd.val < 4 := ZMod.val_lt g₁.toAdd
    have _hb : g₂.toAdd.val < 4 := ZMod.val_lt g₂.toAdd
    have _hc : g₃.toAdd.val < 4 := ZMod.val_lt g₃.toAdd
    have hdiv :
        ((g₁ * g₂).toAdd.val + g₃.toAdd.val) / 4 + (g₁.toAdd.val + g₂.toAdd.val) / 4 =
          (g₂.toAdd.val + g₃.toAdd.val) / 4 + (g₁.toAdd.val + (g₂ * g₃).toAdd.val) / 4 := by
      simp only [toAdd_mul, ZMod.val_add]
      omega
    rw [hdiv]
  one_left := typeIINontrivialFactorSet_one_left

/-- `typeIINontrivialFactorSet` is **not** a twisted coboundary on
`(Multiplicative (ZMod 4), z4HalfSubgroup)`: every coboundary satisfies
`α(x, x) ^ 2 * α(x ^ 2, x ^ 2) = 1` for `x = ofAdd 1`, whereas `typeIINontrivialFactorSet` gives
`1 ^ 2 * (-1) = -1 ≠ 1`. -/
theorem not_isAntiunitaryCoboundary_typeIINontrivialFactorSet :
    ¬ IsAntiunitaryCoboundary z4HalfSubgroup typeIINontrivialFactorSet := by
  rintro ⟨c, hc1, hc⟩
  let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hx_notMem : x ∉ z4HalfSubgroup := by
    rw [mem_z4HalfSubgroup_iff]; dsimp only [x]; decide
  have hx2 : x ^ 2 = Multiplicative.ofAdd 2 := by decide
  have hx2_mem : x ^ 2 ∈ z4HalfSubgroup := by rw [hx2]; simp
  have hx4 : x ^ 2 * x ^ 2 = 1 := by decide
  have h1 : typeIINontrivialFactorSet x x = (c (x ^ 2))⁻¹ := by
    rw [hc x x, antiunitaryCoboundary_self_of_notMem _ c hx_notMem]
  have h2 : typeIINontrivialFactorSet (x ^ 2) (x ^ 2) = c (x ^ 2) ^ 2 := by
    rw [hc (x ^ 2) (x ^ 2), antiunitaryCoboundary_def, circleAction_of_mem _ hx2_mem,
      hx4, hc1, inv_one, mul_one, ← pow_two]
  have hprod :
      typeIINontrivialFactorSet x x ^ 2 * typeIINontrivialFactorSet (x ^ 2) (x ^ 2) = 1 := by
    rw [h1, h2, inv_pow, inv_mul_cancel]
  have hval :
      typeIINontrivialFactorSet x x ^ 2 * typeIINontrivialFactorSet (x ^ 2) (x ^ 2) = -1 := by
    rw [hx2]
    change typeIINontrivialFactorSet (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ^ 2 *
        typeIINontrivialFactorSet (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2) = -1
    simp
  rw [hprod] at hval
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hval
  norm_num at hcoe

end Examples

end PaperLib.Antiunitary
