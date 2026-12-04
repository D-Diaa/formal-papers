module

public import PaperLib.Algebra.DivisionRing.HuaIdentity
public import PaperLib.Algebra.Field.Centralizer

import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
import PaperLib.Algebra.DivisionRing.PowerAdditivity
import Mathlib.Tactic.NoncommRing

/-!
# Degree-Zero Inversion Vanishing, Cartan--Brauer--Hua, and Characteristic-Zero Inversion Identities

This module establishes degree-zero inversion vanishing in arbitrary characteristic, the
Cartan--Brauer--Hua dichotomy and conjugation-invariant skew-kernel subfields, characteristic-zero
degree-$n$ ($n \ne 2$) inversion vanishing, and non-torsion polynomial vanishing tools on division
rings:
1. **Degree-zero inversion vanishing**: on any infinite (in particular, noncommutative) division
   ring $D$, additive maps $f, g : D \to+ M$ into an abelian group satisfying $f(x) = g(x^{-1})$
   ($x \ne 0$) vanish identically.
2. **Cartan--Brauer--Hua theorem and skew-kernel subfields**: every conjugation-invariant subfield
   of $D$ is either central or equal to $\top$, every $2$-divisible inversion- and
   conjugation-closed additive subgroup containing $1$ forms a subfield, and any nonzero skew
   degree-$n$ additive map $h(x) + x^n h(x^{-1}) = 0$ ($2 \ne 0$) has central conjugation-invariant
   kernel subfield.
3. **Characteristic-zero degree-$n$ vanishing and non-torsion polynomials**: vanishing of
   $f(x) = x^n g(x^{-1})$ ($n \ne 2$) on any characteristic-$0$ division ring, together with
   central-value polynomial vanishing along powers of a non-torsion element over a finite center
   and degree-zero sharpness witnesses on `Quaternion ℝ` and `ZMod 3`.

## Main declarations
- `DivisionRing.eq_zero_of_infinite_of_apply_eq_inv_left`,
  `DivisionRing.eq_zero_of_apply_eq_inv_left`, `DivisionRing.eq_zero_of_apply_eq_inv_right`
- `DivisionRing.subfield_le_center_or_eq_top_of_conj_mem`, `DivisionRing.subfieldOfInvAndConjMem`,
  `DivisionRing.skewConjAddHom`, `DivisionRing.skewInvKernelSubfield`,
  `DivisionRing.skewInvKernelSubfield_le_center_of_ne_zero`
- `DivisionRing.eq_zero_of_charZero_of_apply_eq_pow_mul_inv_left`,
  `DivisionRing.eq_zero_of_charZero_of_apply_eq_pow_mul_inv_right`
- `DivisionRing.eq_zero_of_sum_mul_pow_eq_zero_of_forall_pow_ne_one`,
  `DivisionRing.eq_zero_of_sum_mul_pow_mem_center_of_forall_pow_ne_one`
- `DivisionRing.quaternion_eq_zero_of_apply_eq_inv_left`,
  `DivisionRing.zmod_three_apply_eq_self_inv`, `DivisionRing.zmod_three_id_ne_zero`
-/

@[expose] public section

section DegreeZeroInversionIdentity

namespace DivisionRing

variable {D M : Type*} [DivisionRing D] [AddCommGroup M]

/-- On an infinite division ring $D$, any additive maps $f, g : D \to+ M$ into an abelian group $M$
satisfying $f(x) = g(x^{-1})$ for all $x \ne 0$ satisfy $f = 0$. -/
theorem eq_zero_of_infinite_of_apply_eq_inv_left [Infinite D] {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) : f = 0 := by
  have hsum : ∀ b : D, b ≠ 0 → (1 : D) * b ≠ 1 → f b + g b = f 1 := fun b hb0 hb1 ↦ by
    have h1 := hua_apply_sub_apply_mul_self hfg one_ne_zero hb0 hb1; rw [one_mul, mul_one] at h1
    exact add_comm (g b) (f b) ▸ (sub_eq_iff_eq_add.mp h1).symm
  rcases exists_add_ne_zero_and_mul_ne_one (1 : D) with ⟨b₁, b₂, hb₁0, hb₂0, h0, hb₁1, hb₂1, h1⟩
  have hf1 : f 1 = 0 := by
    have h12 := hsum (b₁ + b₂) h0 h1
    rw [map_add, map_add, add_add_add_comm, hsum b₁ hb₁0 hb₁1, hsum b₂ hb₂0 hb₂1] at h12
    simpa using sub_eq_zero_of_eq h12.symm
  have hg_neg : ∀ b : D, g b = -f b := fun b ↦ by
    by_cases hb0 : b = 0; · simp [hb0]
    by_cases hb1 : b = 1; · rw [hb1]; simpa [hf1] using (hfg 1 one_ne_zero).symm
    have hb_eq := hsum b hb0 (by rwa [one_mul]); rw [hf1, add_comm] at hb_eq
    exact eq_neg_of_add_eq_zero_left hb_eq
  ext a; rw [AddMonoidHom.zero_apply]; by_cases ha0 : a = 0; · simp [ha0]
  have ha_eq : ∀ c : D, c ≠ 0 → a * c ≠ 1 → f (a * c * a) - f c = f a := fun c hc0 hac ↦ by
    have h1 := hua_apply_sub_apply_mul_self hfg ha0 hc0 hac; rw [hg_neg c] at h1
    have h2 : f (a * c * a) - f a = f c := by rw [← neg_sub, h1, neg_neg]
    rw [sub_eq_iff_eq_add.mp h2]; abel
  rcases exists_add_ne_zero_and_mul_ne_one a with ⟨c₁, c₂, hc₁0, hc₂0, hc12_0, hc₁1, hc₂1, hc12_1⟩
  have h12 := ha_eq (c₁ + c₂) hc12_0 hc12_1
  have hexp : a * (c₁ + c₂) * a = a * c₁ * a + a * c₂ * a := by noncomm_ring
  rw [hexp, map_add, map_add, add_sub_add_comm, ha_eq c₁ hc₁0 hc₁1, ha_eq c₂ hc₂0 hc₂1] at h12
  simpa using sub_eq_zero_of_eq h12.symm

/-- On an infinite division ring $D$, any additive maps $f, g : D \to+ M$ into an abelian group $M$
satisfying $f(x) = g(x^{-1})$ for all $x \ne 0$ satisfy $g = 0$. -/
theorem eq_zero_of_infinite_of_apply_eq_inv_right [Infinite D] {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) : g = 0 :=
  eq_zero_of_infinite_of_apply_eq_inv_left fun x hx ↦ (inv_inv x ▸ hfg x⁻¹ (inv_ne_zero hx)).symm

/-- On an infinite division ring $D$, any additive map $f : D \to+ M$ into an abelian group $M$
satisfying $f(x) = f(x^{-1})$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_infinite_of_apply_eq_self_inv [Infinite D] {f : D →+ M}
    (hf : ∀ x : D, x ≠ 0 → f x = f x⁻¹) : f = 0 := eq_zero_of_infinite_of_apply_eq_inv_left hf

/-- On an infinite division ring $D$, any additive map $f : D \to+ M$ into an abelian group $M$
satisfying $f(x) + f(x^{-1}) = 0$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_infinite_of_add_apply_inv_eq_zero [Infinite D] {f : D →+ M}
    (hf : ∀ x : D, x ≠ 0 → f x + f x⁻¹ = 0) : f = 0 := eq_zero_of_infinite_of_apply_eq_inv_left
  (g := -f) fun x hx ↦ by rw [AddMonoidHom.neg_apply, eq_neg_of_add_eq_zero_left (hf x hx)]

/-- On a noncommutative division ring $D$, any additive maps $f, g : D \to+ M$ into an abelian
group $M$ satisfying $f(x) = g(x^{-1})$ for all $x \ne 0$ satisfy $f = 0$. -/
theorem eq_zero_of_apply_eq_inv_left (hD : ¬ IsMulCommutative D) {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) : f = 0 := by
  have := infinite_of_not_isMulCommutative hD; exact eq_zero_of_infinite_of_apply_eq_inv_left hfg

/-- On a noncommutative division ring $D$, any additive maps $f, g : D \to+ M$ into an abelian
group $M$ satisfying $f(x) = g(x^{-1})$ for all $x \ne 0$ satisfy $g = 0$. -/
theorem eq_zero_of_apply_eq_inv_right (hD : ¬ IsMulCommutative D) {f g : D →+ M}
    (hfg : ∀ x : D, x ≠ 0 → f x = g x⁻¹) : g = 0 := by
  have := infinite_of_not_isMulCommutative hD; exact eq_zero_of_infinite_of_apply_eq_inv_right hfg

/-- On a noncommutative division ring $D$, any additive map $f : D \to+ M$ into an abelian group
$M$ satisfying $f(x) = f(x^{-1})$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_apply_eq_self_inv (hD : ¬ IsMulCommutative D) {f : D →+ M}
    (hf : ∀ x : D, x ≠ 0 → f x = f x⁻¹) : f = 0 := eq_zero_of_apply_eq_inv_left hD hf

/-- On a noncommutative division ring $D$, any additive map $f : D \to+ M$ into an abelian group
$M$ satisfying $f(x) + f(x^{-1}) = 0$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_add_apply_inv_eq_zero (hD : ¬ IsMulCommutative D) {f : D →+ M}
    (hf : ∀ x : D, x ≠ 0 → f x + f x⁻¹ = 0) : f = 0 := by
  have := infinite_of_not_isMulCommutative hD
  exact eq_zero_of_infinite_of_add_apply_inv_eq_zero hf

end DivisionRing

end DegreeZeroInversionIdentity

section CartanBrauerHuaAndCharZero

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- **Cartan--Brauer--Hua theorem**: on any division ring $D$, every subfield $K \le D$ closed
under conjugation by all nonzero $g \in D$ satisfies $K \le Z(D)$ or $K = \top$. -/
theorem subfield_le_center_or_eq_top_of_conj_mem (K : Subfield D)
    (hconj : ∀ g : D, g ≠ 0 → ∀ x ∈ K, g * x * g⁻¹ ∈ K) :
    K ≤ Subfield.center D ∨ K = ⊤ := by
  by_cases hle : K ≤ Subfield.center D; · exact Or.inl hle
  refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
  obtain ⟨u, huK, huZ⟩ : ∃ u ∈ K, u ∉ Subfield.center D := by
    by_contra hall; push Not at hall; exact hle hall
  have hmem_of_ne : ∀ w : D, w * u ≠ u * w → w ∈ K := fun w hwu ↦ by
    have hw0 : w ≠ 0 := fun h0 ↦ hwu (by simp [h0])
    have hw1 : 1 + w ≠ 0 := fun h0 ↦ hwu (by
      rw [eq_neg_of_add_eq_zero_right h0, neg_one_mul, mul_neg_one])
    let v : D := w * u * w⁻¹ - u
    have hvK : v ∈ K := K.sub_mem (hconj w hw0 u huK) huK
    have hv0 : v ≠ 0 := fun hv0 ↦ hwu (by
      have heq := congrArg (· * w) (sub_eq_zero.mp hv0)
      simpa only [mul_assoc, inv_mul_cancel₀ hw0, mul_one] using heq)
    let z : D := (1 + w) * u * (1 + w)⁻¹ - u
    have hzK : z ∈ K := K.sub_mem (hconj (1 + w) hw1 u huK) huK
    have hz_eq : z = v * (w * (1 + w)⁻¹) := by
      have hmul : z * (1 + w) = v * w := by
        dsimp only [z, v]; rw [sub_mul, mul_assoc ((1 + w) * u), inv_mul_cancel₀ hw1, mul_one,
          sub_mul, mul_assoc (w * u), inv_mul_cancel₀ hw0, mul_one]; noncomm_ring
      simpa only [mul_assoc, mul_inv_cancel₀ hw1, mul_one] using congrArg (· * (1 + w)⁻¹) hmul
    have hyK : w * (1 + w)⁻¹ ∈ K := by
      simpa only [hz_eq, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul] using
        K.mul_mem (K.inv_mem hvK) hzK
    have h1y : 1 - w * (1 + w)⁻¹ = (1 + w)⁻¹ := mul_right_cancel₀ hw1 (by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw1, mul_one]; abel)
    have h1wK : 1 + w ∈ K := by simpa only [h1y, inv_inv] using K.inv_mem (K.sub_mem K.one_mem hyK)
    simpa only [add_sub_cancel_left] using K.sub_mem h1wK K.one_mem
  by_cases hxu : x * u = u * x
  · obtain ⟨g, hgu⟩ := not_forall.mp (mt Subfield.mem_center_iff.mpr huZ)
    have hgK : g ∈ K := hmem_of_ne g hgu
    have hxg_ne : (x + g) * u ≠ u * (x + g) := fun heq ↦
      hgu (by linear_combination (norm := noncomm_ring) heq - hxu)
    simpa only [add_sub_cancel_right] using K.sub_mem (hmem_of_ne (x + g) hxg_ne) hgK
  · exact hmem_of_ne x hxu

/-- Any $2$-divisible additive subgroup $A \subseteq D$ containing $1$ and closed under inversion
and nonzero conjugation forms a subfield of $D$. -/
def subfieldOfInvAndConjMem (A : AddSubgroup D) (h1 : (1 : D) ∈ A)
    (hdiv2 : ∀ x : D, 2 * x ∈ A → x ∈ A) (hinv : ∀ x ∈ A, x⁻¹ ∈ A)
    (hconj : ∀ g : D, g ≠ 0 → ∀ x ∈ A, g * x * g⁻¹ ∈ A) : Subfield D where
  carrier := A; one_mem' := h1; zero_mem' := A.zero_mem
  add_mem' := A.add_mem; neg_mem' := A.neg_mem; inv_mem' {x} hx := hinv x hx
  mul_mem' {a b} ha hb := by
    have hjord : ∀ u ∈ A, ∀ v ∈ A, u * v * u ∈ A := fun u hu v hv ↦ by
      by_cases hu0 : u = 0; · simp [hu0, A.zero_mem]
      by_cases hv0 : v = 0; · simp [hv0, A.zero_mem]
      by_cases huv : u * v = 1; · rwa [huv, one_mul]
      have hrhs : u⁻¹ + (v⁻¹ - u)⁻¹ ∈ A :=
        A.add_mem (hinv u hu) (hinv _ (A.sub_mem (hinv v hv) hu))
      rw [← hua_identity hu0 hv0 huv] at hrhs
      have hdiff : u - u * v * u ∈ A := by simpa only [inv_inv] using hinv _ hrhs
      simpa only [sub_sub_cancel] using A.sub_mem hu hdiff
    have hmul_sq : ∀ c ∈ A, a * c ^ 2 ∈ A := fun c hc ↦ by
      by_cases hc0 : c = 0; · simp [hc0, A.zero_mem]
      have hconj_c := hconj c⁻¹ (inv_ne_zero hc0) (c * a * c) (hjord c hc a ha)
      have hsimp : c⁻¹ * (c * a * c) * (c⁻¹)⁻¹ = a * c ^ 2 := by
        rw [inv_inv, sq, ← mul_assoc c⁻¹ (c * a) c, ← mul_assoc c⁻¹ c a, inv_mul_cancel₀ hc0,
          one_mul, mul_assoc]
      rwa [hsimp] at hconj_c
    refine hdiv2 (a * b) ?_
    rw [(by noncomm_ring : 2 * (a * b) = a * (b + 1) ^ 2 - a * b ^ 2 - a)]
    exact A.sub_mem (A.sub_mem (hmul_sq (b + 1) (A.add_mem hb h1)) (hmul_sq b hb)) ha

/-- Definitional unfolding of the carrier of `DivisionRing.subfieldOfInvAndConjMem`. -/
lemma subfieldOfInvAndConjMem_def (A : AddSubgroup D) (h1 : (1 : D) ∈ A)
    (hdiv2 : ∀ x : D, 2 * x ∈ A → x ∈ A) (hinv : ∀ x ∈ A, x⁻¹ ∈ A)
    (hconj : ∀ g : D, g ≠ 0 → ∀ x ∈ A, g * x * g⁻¹ ∈ A) :
    (subfieldOfInvAndConjMem A h1 hdiv2 hinv hconj : Set D) = A := rfl

/-- Membership in `DivisionRing.subfieldOfInvAndConjMem` coincides with membership in $A$. -/
@[simp, grind =] lemma mem_subfieldOfInvAndConjMem_iff (A : AddSubgroup D) (h1 : (1 : D) ∈ A)
    (hdiv2 : ∀ x : D, 2 * x ∈ A → x ∈ A) (hinv : ∀ x ∈ A, x⁻¹ ∈ A)
    (hconj : ∀ g : D, g ≠ 0 → ∀ x ∈ A, g * x * g⁻¹ ∈ A) {x : D} :
    x ∈ subfieldOfInvAndConjMem A h1 hdiv2 hinv hconj ↔ x ∈ A := Iff.rfl

/-- Conjugated additive map $\varphi_g(x) = g^{-1} h(g x g^{-1})$ for $h : D \to+ D$. -/
def skewConjAddHom (h : D →+ D) (g : D) : D →+ D where
  toFun x := g⁻¹ * h (g * x * g⁻¹); map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul, map_add, mul_add]

/-- Definitional unfolding of `DivisionRing.skewConjAddHom`. -/
lemma skewConjAddHom_def (h : D →+ D) (g : D) :
    skewConjAddHom h g =
      { toFun := fun x ↦ g⁻¹ * h (g * x * g⁻¹)
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [mul_add, add_mul, map_add, mul_add] } := rfl

/-- Applying `DivisionRing.skewConjAddHom h g` to $x \in D$ evaluates to $g^{-1} h(g x g^{-1})$. -/
@[simp, defeq, grind =] lemma skewConjAddHom_apply (h : D →+ D) (g x : D) :
    skewConjAddHom h g x = g⁻¹ * h (g * x * g⁻¹) := rfl

/-- If $h : D \to+ D$ satisfies $h(x) + x^n h(x^{-1}) = 0$ ($x \ne 0$) and $g \ne 0$, then
`DivisionRing.skewConjAddHom h g` satisfies the same skew degree-$n$ inversion identity. -/
lemma skewConjAddHom_add_pow_mul_inv {n : ℕ} {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) {g : D} (hg : g ≠ 0) {x : D} (hx : x ≠ 0) :
    skewConjAddHom h g x + x ^ n * skewConjAddHom h g x⁻¹ = 0 := by
  have hy0 : conjRingHom hg x ≠ 0 := mul_ne_zero (mul_ne_zero hg hx) (inv_ne_zero hg)
  have hpow : (conjRingHom hg x) ^ n = g * x ^ n * g⁻¹ := (map_pow (conjRingHom hg) x n).symm
  have hinv : (conjRingHom hg x)⁻¹ = g * x⁻¹ * g⁻¹ := (map_inv₀ (conjRingHom hg) x).symm
  have heq := congrArg (g⁻¹ * ·) (hh (conjRingHom hg x) hy0)
  rw [mul_zero, mul_add, hpow, hinv, conjRingHom_apply] at heq
  simpa only [skewConjAddHom_apply, mul_assoc, inv_mul_cancel_left₀ hg] using heq

/-- The conjugation-invariant kernel subfield $K_h = \{w \in D \mid \forall g \ne 0,\; h(g w
g^{-1}) = 0\}$ associated to a skew degree-$n$ map $h(x) + x^n h(x^{-1}) = 0$ ($2 \ne 0$). -/
def skewInvKernelSubfield (h2 : (2 : D) ≠ 0) {n : ℕ} {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : Subfield D :=
  subfieldOfInvAndConjMem
    { carrier := {w : D | ∀ g : D, g ≠ 0 → h (g * w * g⁻¹) = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {a b} ha hb g hg ↦ by
        rw [mul_add, add_mul, map_add, ha g hg, hb g hg, add_zero]
      neg_mem' := fun {a} ha g hg ↦ by rw [mul_neg, neg_mul, map_neg, ha g hg, neg_zero] }
    (fun g hg ↦ by
      rw [mul_one, mul_inv_cancel₀ hg]; have h1 := hh 1 one_ne_zero
      rw [one_pow, inv_one, one_mul, ← two_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left h2)
    (fun x hx g hg ↦ by
      have hgx := hx g hg; have heq : g * (2 * x) * g⁻¹ = 2 * (g * x * g⁻¹) := by noncomm_ring
      have hmap : h (2 * (g * x * g⁻¹)) = 2 * h (g * x * g⁻¹) := by rw [two_mul, map_add, two_mul]
      rw [heq, hmap] at hgx; exact (mul_eq_zero.mp hgx).resolve_left h2)
    (fun x hx g hg ↦ by
      by_cases hx0 : x = 0; · simp [hx0]
      have hy0 : conjRingHom hg x ≠ 0 := mul_ne_zero (mul_ne_zero hg hx0) (inv_ne_zero hg)
      have heq := hh (conjRingHom hg x) hy0; rw [← map_inv₀ (conjRingHom hg) x] at heq
      rw [conjRingHom_apply, conjRingHom_apply, hx g hg, zero_add] at heq
      exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero n hy0))
    (fun u hu x hx g hg ↦ by
      simpa only [mul_inv_rev, mul_assoc] using hx (g * u) (mul_ne_zero hg hu))

/-- Definitional unfolding of the carrier of `DivisionRing.skewInvKernelSubfield`. -/
lemma skewInvKernelSubfield_def (h2 : (2 : D) ≠ 0) {n : ℕ} {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) :
    (skewInvKernelSubfield h2 hh : Set D) = {w : D | ∀ g : D, g ≠ 0 → h (g * w * g⁻¹) = 0} := rfl

/-- An element $w \in D$ belongs to `DivisionRing.skewInvKernelSubfield h2 hh` if and only if
$h(g w g^{-1}) = 0$ for every nonzero $g \in D$. -/
@[simp, grind =] lemma mem_skewInvKernelSubfield_iff (h2 : (2 : D) ≠ 0) {n : ℕ} {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) {w : D} :
    w ∈ skewInvKernelSubfield h2 hh ↔ ∀ g : D, g ≠ 0 → h (g * w * g⁻¹) = 0 :=
  mem_subfieldOfInvAndConjMem_iff _ _ _ _ _

/-- On a division ring $D$ ($(2 : D) \ne 0$), if $h : D \to+ D$ is nonzero with
$h(x) + x^n h(x^{-1}) = 0$ ($x \ne 0$), `DivisionRing.skewInvKernelSubfield` lies in $Z(D)$. -/
theorem skewInvKernelSubfield_le_center_of_ne_zero (h2 : (2 : D) ≠ 0) {n : ℕ} {h : D →+ D}
    (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) (hne : h ≠ 0) :
    skewInvKernelSubfield h2 hh ≤ Subfield.center D := by
  have hconj : ∀ u : D, u ≠ 0 → ∀ x ∈ skewInvKernelSubfield h2 hh,
      u * x * u⁻¹ ∈ skewInvKernelSubfield h2 hh := fun u hu x hx g hg ↦ by
    simpa [mul_assoc] using (mem_skewInvKernelSubfield_iff h2 hh).mp hx (g * u) (mul_ne_zero hg hu)
  rcases subfield_le_center_or_eq_top_of_conj_mem _ hconj with hle | htop; · exact hle
  refine False.elim (hne (AddMonoidHom.ext fun x ↦ ?_))
  simpa using (mem_skewInvKernelSubfield_iff h2 hh).mp (htop ▸ Subfield.mem_top x) 1 one_ne_zero

/-- In a characteristic-$0$ division ring $D$, $\Phi_n(2) - \Phi_n(1) - 2 = 2^n - 4 \ne 0$ for
every even $n \ge 4$. -/
lemma huaPhi_two_sub_huaPhi_one_sub_two_ne_zero [CharZero D] {n : ℕ} (heven : Even n)
    (hn : 4 ≤ n) : huaPhi n (2 : D) - huaPhi n (1 : D) - 2 ≠ 0 := by
  have h12 : (1 : D) - 2 = -1 := by norm_num
  have h4 : (4 : D) = 2 + 2 := by norm_num
  have heq : huaPhi n (2 : D) - huaPhi n (1 : D) - 2 = (2 : D) ^ n - 4 := by
    rw [huaPhi_one_right (by omega), huaPhi_apply, h12, heven.neg_one_pow, sub_self, zero_add, h4]
    abel
  rw [heq]; intro h0
  have hnat : 2 ^ n = 4 := Nat.cast_injective (R := D) (by simpa using sub_eq_zero.mp h0)
  have hge : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn; omega

/-- On a characteristic-$0$ division ring $D$, for any even $n \ge 4$, every additive map
$f : D \to+ D$ satisfying $f(x) = x^n f(x^{-1})$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_charZero_of_even_of_apply_eq_pow_mul_self_inv [CharZero D] {f : D →+ D} {n : ℕ}
    (heven : Even n) (hn : 4 ≤ n) (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  ext x; rw [AddMonoidHom.zero_apply]
  have heq := shifted_huaPhi_mul_eq_zero_of_even heven (by omega) hf (Commute.one_right x)
    one_ne_zero; rw [one_add_one_eq_two] at heq
  exact (mul_eq_zero.mp heq).resolve_left (huaPhi_two_sub_huaPhi_one_sub_two_ne_zero heven hn)

/-- On a characteristic-$0$ division ring $D$, for any even $n \ge 4$, every additive map
$h : D \to+ D$ satisfying $h(x) + x^n h(x^{-1}) = 0$ for all $x \ne 0$ vanishes identically. -/
theorem eq_zero_of_charZero_of_even_of_add_pow_mul_inv [CharZero D] {h : D →+ D} {n : ℕ}
    (heven : Even n) (hn : 4 ≤ n) (hh : ∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0) : h = 0 := by
  ext x; rw [AddMonoidHom.zero_apply]
  have heq := shifted_huaPhi_mul_eq_zero_of_add_pow_mul_inv (by omega) hh (Commute.one_right x)
    one_ne_zero (heven.neg_pow 1).symm; rw [one_add_one_eq_two] at heq
  exact (mul_eq_zero.mp heq).resolve_left (huaPhi_two_sub_huaPhi_one_sub_two_ne_zero heven hn)

/-- On a characteristic-$0$ division ring $D$, if $n \ne 2$ and $f, g : D \to+ D$ satisfy
$f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then $f = 0$. -/
theorem eq_zero_of_charZero_of_apply_eq_pow_mul_inv_left [CharZero D] {n : ℕ} (hn : n ≠ 2)
    {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = 0 := by
  have : Infinite D := Infinite.of_injective (Nat.cast : ℕ → D) Nat.cast_injective
  rcases eq_or_ne n 0 with rfl | hn0
  · exact eq_zero_of_infinite_of_apply_eq_inv_left fun x hx ↦ by simpa using hfg x hx
  have hsub : ∀ x : D, x ≠ 0 → (f - g) x + x ^ n * (f - g) x⁻¹ = 0 :=
    fun _ ↦ sub_apply_add_pow_mul_inv_eq_zero hfg
  have hfg_eq : f = g := sub_eq_zero.mp (by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · exact eq_zero_of_charZero_of_even_of_add_pow_mul_inv ⟨m, rfl⟩ (by omega) hsub
    · exact eq_zero_of_odd_of_add_pow_mul_inv two_ne_zero hodd hsub)
  subst hfg_eq; rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · exact eq_zero_of_charZero_of_even_of_apply_eq_pow_mul_self_inv ⟨m, rfl⟩ (by omega) hfg
  · exact eq_zero_of_odd_of_apply_eq_pow_mul_inv two_ne_zero hodd hfg

/-- On a characteristic-$0$ division ring $D$, if $n \ne 2$ and $f, g : D \to+ D$ satisfy
$f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then $g = 0$. -/
theorem eq_zero_of_charZero_of_apply_eq_pow_mul_inv_right [CharZero D] {n : ℕ} (hn : n ≠ 2)
    {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : g = 0 :=
  eq_zero_of_charZero_of_apply_eq_pow_mul_inv_left hn fun _ hx ↦ symm_of_apply_eq_pow_mul_inv hfg hx

/-- If $t \ne 0$ satisfies $t^k \ne 1$ for all $k \ge 1$ and $\sum_{j < N} d_j (t^r)^j = 0$ for all
$r \in \mathbb{N}$, then $d_i = 0$ for every $i < N$. -/
lemma eq_zero_of_sum_mul_pow_eq_zero_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) {N : ℕ} {d : ℕ → D}
    (hd : ∀ r : ℕ, ∑ j ∈ Finset.range N, d j * (t ^ r) ^ j = 0) {i : ℕ} (hi : i < N) : d i = 0 :=
  eq_zero_of_sum_mul_pow_eq_zero_of_infinite (infinite_range_pow_of_forall_pow_ne_one ht0 ht)
    (fun _ ha _ hb ↦ commute_range_pow t ha hb) (by rintro _ ⟨r, rfl⟩; exact hd r) hi

/-- If $t \ne 0$ satisfies $t^k \ne 1$ ($k \ge 1$) and a four-term power combination with strictly
dominant exponent $m_4$ vanishes at $t^r$ for all $r \in \mathbb{N}$, then $c_4 = 0$. -/
lemma eq_zero_of_four_mul_pow_eq_zero_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) {m₁ m₂ m₃ m₄ : ℕ} (h14 : m₁ < m₄) (h24 : m₂ < m₄)
    (h34 : m₃ < m₄) {c₁ c₂ c₃ c₄ : D} (hsum : ∀ r : ℕ, c₁ * (t ^ r) ^ m₁ + c₂ * (t ^ r) ^ m₂ +
    c₃ * (t ^ r) ^ m₃ + c₄ * (t ^ r) ^ m₄ = 0) : c₄ = 0 := by
  let d : ℕ → D := fun j ↦ (if j = m₁ then c₁ else 0) + (if j = m₂ then c₂ else 0) +
    (if j = m₃ then c₃ else 0) + (if j = m₄ then c₄ else 0)
  have hd : ∀ r : ℕ, ∑ j ∈ Finset.range (m₄ + 1), d j * (t ^ r) ^ j = 0 := fun r ↦ by
    simp only [d, add_mul, Finset.sum_add_distrib]
    rw [sum_range_ite_eq_mul_pow (by omega), sum_range_ite_eq_mul_pow (by omega),
      sum_range_ite_eq_mul_pow (by omega), sum_range_ite_eq_mul_pow (Nat.lt_succ_self m₄)]
    exact hsum r
  have hm₄ := eq_zero_of_sum_mul_pow_eq_zero_of_forall_pow_ne_one ht0 ht hd (Nat.lt_succ_self m₄)
  simpa [d, Nat.ne_of_gt h14, Nat.ne_of_gt h24, Nat.ne_of_gt h34] using hm₄

/-- If $t \ne 0$ satisfies $t^k \ne 1$ ($k \ge 1$) and a three-term power combination with strictly
dominant exponent $m_3$ vanishes at $t^r$ for all $r \in \mathbb{N}$, then $c_3 = 0$. -/
lemma eq_zero_of_three_mul_pow_eq_zero_of_forall_pow_ne_one {t : D} (ht0 : t ≠ 0)
    (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) {m₁ m₂ m₃ : ℕ} (h13 : m₁ < m₃) (h23 : m₂ < m₃) {c₁ c₂ c₃ : D}
    (hsum : ∀ r : ℕ, c₁ * (t ^ r) ^ m₁ + c₂ * (t ^ r) ^ m₂ + c₃ * (t ^ r) ^ m₃ = 0) : c₃ = 0 :=
  eq_zero_of_four_mul_pow_eq_zero_of_forall_pow_ne_one ht0 ht (Nat.zero_lt_of_lt h13) h13 h23
    (c₁ := 0) fun r ↦ by simpa using hsum r

/-- Over a division ring $D$ with finite center $Z(D)$, if $t \ne 0$ has $t^k \ne 1$ ($k \ge 1$) and
$\sum_{j=0}^{N-1} d_j (t^r)^j \in Z(D)$ ($r \in \mathbb{N}$), then $d_i = 0$ for $1 \le i < N$. -/
lemma eq_zero_of_sum_mul_pow_mem_center_of_forall_pow_ne_one [Finite (Subring.center D)] {t : D}
    (ht0 : t ≠ 0) (ht : ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1) {N : ℕ} {d : ℕ → D}
    (hmem : ∀ r : ℕ, ∑ j ∈ Finset.range N, d j * (t ^ r) ^ j ∈ Subring.center D)
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < N) : d i = 0 := by
  let Z : Set D := Subring.center D; have hZ_fin : Z.Finite := Set.toFinite Z
  let S : Set D := Set.range (fun r : ℕ ↦ t ^ r)
  have hS_inf := infinite_range_pow_of_forall_pow_ne_one ht0 ht
  let P : D → D := fun z ↦ ∑ j ∈ Finset.range N, d j * z ^ j
  obtain ⟨w₀, _, hw₀_inf⟩ : ∃ w₀ ∈ Z, {s : D | s ∈ S ∧ P s = w₀}.Infinite := by
    by_contra hno; push Not at hno; refine hS_inf ((hZ_fin.biUnion hno).subset fun s hs ↦ ?_)
    rcases hs with ⟨r, rfl⟩; exact Set.mem_biUnion (hmem r) ⟨⟨r, rfl⟩, rfl⟩
  let d' : ℕ → D := fun j ↦ d j + (if j = 0 then -w₀ else 0)
  have hd'_vanish : ∀ s ∈ {s : D | s ∈ S ∧ P s = w₀},
      ∑ j ∈ Finset.range N, d' j * s ^ j = 0 := fun s hs ↦ by
    simp only [d', add_mul, Finset.sum_add_distrib]
    have hsP : ∑ j ∈ Finset.range N, d j * s ^ j = w₀ := hs.2
    rw [sum_range_ite_eq_mul_pow (by omega : 0 < N) (-w₀) s, pow_zero, mul_one, hsP, add_neg_cancel]
  have hi_zero := eq_zero_of_sum_mul_pow_eq_zero_of_infinite hw₀_inf (fun _ ha _ hb ↦
    commute_range_pow t ha.1 hb.1) hd'_vanish hiN
  have hi0 : i ≠ 0 := by omega
  simpa [d', hi0] using hi_zero

/-- Distinct natural powers $u^b$ and $u^a$ ($a < b$) of a nonzero non-torsion element $u \in D$
have nonzero difference $u^b - u^a \ne 0$. -/
lemma pow_ne_pow_of_forall_pow_ne_one {u : D} (hu0 : u ≠ 0) (hu_ord : ∀ k : ℕ, 1 ≤ k → u ^ k ≠ 1)
    {a b : ℕ} (hab : a < b) : u ^ b - u ^ a ≠ 0 := by
  intro hsub; have h1 : u ^ a * u ^ (b - a) = u ^ a * 1 := by
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hab.le, sub_eq_zero.mp hsub]
  exact hu_ord (b - a) (by omega) (mul_left_cancel₀ (pow_ne_zero a hu0) h1)

/-- For any nonzero non-torsion element $u \in D$ and $m \ge 2$, one has $u^m - u \ne 0$. -/
lemma pow_sub_self_ne_zero_of_forall_pow_ne_one {u : D} (hu0 : u ≠ 0)
    (hu_ord : ∀ k : ℕ, 1 ≤ k → u ^ k ≠ 1) {m : ℕ} (hm : 2 ≤ m) : u ^ m - u ≠ 0 := by
  simpa using pow_ne_pow_of_forall_pow_ne_one hu0 hu_ord hm

end DivisionRing

end CartanBrauerHuaAndCharZero

section CartanBrauerHuaWitnesses

namespace DivisionRing

/-- On $\mathbb{H} = \mathrm{Quaternion}\;\mathbb{R}$, any additive maps $f, g : \mathbb{H} \to+ M$
into an abelian group $M$ satisfying $f(x) = g(x^{-1})$ for all $x \ne 0$ satisfy $f = 0$. -/
theorem quaternion_eq_zero_of_apply_eq_inv_left {M : Type*} [AddCommGroup M]
    {f g : Quaternion ℝ →+ M} (hfg : ∀ x : Quaternion ℝ, x ≠ 0 → f x = g x⁻¹) : f = 0 :=
  eq_zero_of_apply_eq_inv_left not_isMulCommutative_quaternion_real hfg

/-- On $\mathbb{Z}/3\mathbb{Z}$, the identity additive homomorphism $f = \mathrm{id}$ satisfies
$f(x) = f(x^{-1})$ for all $x \ne 0$. -/
theorem zmod_three_apply_eq_self_inv {x : ZMod 3} (hx : x ≠ 0) :
    AddMonoidHom.id (ZMod 3) x = AddMonoidHom.id (ZMod 3) x⁻¹ := by
  have hsq : ∀ y : ZMod 3, y ≠ 0 → y * y = 1 := by decide
  exact (inv_eq_of_mul_eq_one_right (hsq x hx)).symm

/-- The identity additive homomorphism on $\mathbb{Z}/3\mathbb{Z}$ is nonzero. -/
theorem zmod_three_id_ne_zero : AddMonoidHom.id (ZMod 3) ≠ 0 :=
  fun h ↦ one_ne_zero (DFunLike.congr_fun h 1)

end DivisionRing

end CartanBrauerHuaWitnesses
