module

public import PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.GaussReduction
public import PaperLib.NumberTheory.BinaryQuadraticForm.OrderNorm.Defs
public import PaperLib.NumberTheory.QuadraticForm.GaussComposition

/-!
# Cox Norm-Form Representation Theorem and Constructive Coordinate Extraction

This module proves Cox's Theorem 7.7 / Theorem 5.1 bridge under standard Lean axioms between
invertible integral ideals of imaginary quadratic orders
$\mathcal{O}_{-n} = \mathbb{Z}[(-n + \sqrt{-n})/2]$ inside $K = \mathbb{Q}(\sqrt{-n})$ and
integer representations by primitive positive definite binary quadratic forms
$f \in \mathrm{posDef}(n) \cap \mathrm{primitiveForms}(-n)$, together with constructive
coordinate extraction from any $\mathbb{Z}$-spanning pair $(\alpha, \beta)$ via rational-axis
reduction (`rationalAxisPair`), integer norm normalization (`intBasisNormForm`), and terminating
Gauss reduction (`gaussReduceMatrix`).

## Main declarations

- `TauCeti.BinaryQuadraticForm.intBasisNormForm`,
  `TauCeti.BinaryQuadraticForm.intBasisNormForm_def`,
  `TauCeti.BinaryQuadraticForm.intBasisNormForm_zero_zero`,
  `TauCeti.BinaryQuadraticForm.cox_intBasisNormForm_spec`,
  `TauCeti.BinaryQuadraticForm.intBasisNormForm_mem_posDef_inf_primitiveForms`,
  `TauCeti.BinaryQuadraticForm.posDefProperClassToPic_intBasisNormForm`,
  `TauCeti.BinaryQuadraticForm.posDefProperClass_intBasisNormForm_eq`
- `TauCeti.BinaryQuadraticForm.exists_isCoprime_eval_eq_iff_exists_integral_invertibleIdeal`,
  `TauCeti.BinaryQuadraticForm.exists_eval_eq_iff_exists_integral_invertibleIdeal`,
  `TauCeti.BinaryQuadraticForm.exists_eval_eq_iff_exists_integral_invertibleIdeal_of_squarefree`
- `TauCeti.BinaryQuadraticForm.rationalAxisPair`,
  `TauCeti.BinaryQuadraticForm.rationalAxisPair_def`,
  `TauCeti.BinaryQuadraticForm.rationalAxisPair_zero_left`,
  `TauCeti.BinaryQuadraticForm.extractReprCoords`,
  `TauCeti.BinaryQuadraticForm.extractReprCoords_def`,
  `TauCeti.BinaryQuadraticForm.extractReprCoords_zero`,
  `TauCeti.BinaryQuadraticForm.eval_extractReprCoords`,
  `TauCeti.BinaryQuadraticForm.isCoprime_extractReprCoords_of_squarefree`
-/

public section

open FractionalIdeal MulAction QuadraticAlgebra
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields TauCeti.QuadraticOrder

/-! ### 1. Integer Norm Form Normalization and Picard Class Identification -/

/-- **Primitive integer norm form** $\widetilde{Q}_{\alpha, \beta} \in
\mathrm{BinaryQuadraticForm}\,\mathbb{Z}$ of two elements $\alpha, \beta \in \mathbb{Q}(\sqrt{D})$:
extracts the integer numerators of `basisNormForm α β` and takes the primitive part `primPart`.
When $(\alpha, \beta)$ is an oriented $\mathbb{Z}$-basis ($\mathrm{im}(\alpha \bar{\beta}) < 0$)
of an invertible fractional ideal $I$ of $\mathcal{O}_{-n}$, `intBasisNormForm α β` equals
$\mathrm{N}(I)^{-1} Q_{\alpha, \beta}$ and represents the proper form class corresponding to
$[I] \in \mathrm{Pic}(\mathcal{O}_{-n})$. -/
def intBasisNormForm {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) : BinaryQuadraticForm ℤ :=
  let q := basisNormForm α β
  let d : ℕ := q.a.den.lcm (q.b.den.lcm q.c.den)
  (⟨((d : ℚ) * q.a).num, ((d : ℚ) * q.b).num, ((d : ℚ) * q.c).num⟩ :
    BinaryQuadraticForm ℤ).primPart

/-- Definitional formula for `intBasisNormForm`. -/
theorem intBasisNormForm_def {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    intBasisNormForm α β =
      (let q := basisNormForm α β
       let d : ℕ := q.a.den.lcm (q.b.den.lcm q.c.den)
       (⟨((d : ℚ) * q.a).num, ((d : ℚ) * q.b).num, ((d : ℚ) * q.c).num⟩ :
         BinaryQuadraticForm ℤ).primPart) := by
  rw [intBasisNormForm]

/-- `intBasisNormForm` vanishes at `(0, 0)`. -/
@[simp, grind =]
theorem intBasisNormForm_zero_zero {D : ℤ} :
    intBasisNormForm (0 : QuadraticAlgebra ℚ (D : ℚ) 0) 0 = 0 := by
  rw [intBasisNormForm_def]
  simp only [basisNormForm_a, QuadraticAlgebra.norm_zero, Rat.den_ofNat, basisNormForm_b,
    star_zero, mul_zero, map_zero, neg_zero, basisNormForm_c, Nat.lcm_self, Nat.cast_one,
    Rat.num_ofNat, primPart_eq_zero_iff]
  rfl

private theorem intBasisNormForm_eq_of_basisNormForm_eq_pos_smul {D : ℤ}
    {α β : QuadraticAlgebra ℚ (D : ℚ) 0} {g : BinaryQuadraticForm ℤ} {c : ℚ}
    (hc : 0 < c) (hgp : g.IsPrimitive)
    (hq : basisNormForm α β = c • g.map (Int.castRingHom ℚ)) :
    intBasisNormForm α β = g := by
  set q := basisNormForm α β
  set d : ℕ := q.a.den.lcm (q.b.den.lcm q.c.den)
  have hd_pos : 0 < d := Nat.lcm_pos q.a.den_pos (Nat.lcm_pos q.b.den_pos q.c.den_pos)
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hd_den_a : q.a.den ∣ d := Nat.dvd_lcm_left _ _
  have hd_den_b : q.b.den ∣ d := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  have hd_den_c : q.c.den ∣ d := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have hint_q (r : ℚ) (hden : r.den ∣ d) : (((d : ℚ) * r).num : ℚ) = (d : ℚ) * r := by
    apply Rat.intCast_num_of_den_eq_one
    obtain ⟨m, hm⟩ := hden
    have hr : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have hcast : ((d : ℚ) * r) = ((r.num * (m : ℤ) : ℤ) : ℚ) := by
      rw [hm]; push_cast; linear_combination (m : ℚ) * hr
    rw [hcast]
    exact Rat.den_intCast _
  set h : BinaryQuadraticForm ℤ :=
    ⟨((d : ℚ) * q.a).num, ((d : ℚ) * q.b).num, ((d : ℚ) * q.c).num⟩
  have hh_map : h.map (Int.castRingHom ℚ) = ((d : ℚ) * c) • g.map (Int.castRingHom ℚ) := by
    have h1 : h.map (Int.castRingHom ℚ) = (d : ℚ) • q := by
      ext
      · simpa only [map_a, eq_intCast, smul_a', smul_eq_mul] using hint_q q.a hd_den_a
      · simpa only [map_b, eq_intCast, smul_b', smul_eq_mul] using hint_q q.b hd_den_b
      · simpa only [map_c, eq_intCast, smul_c', smul_eq_mul] using hint_q q.c hd_den_c
    rw [h1, hq, smul_smul]
  set s : ℚ := (d : ℚ) * c
  have hs_pos : 0 < s := mul_pos hdQ_pos hc
  obtain ⟨u, v, w, huvw⟩ := hgp.exists_linearCombination_eq_one
  have hha : (h.a : ℚ) = s * (g.a : ℚ) := by
    simpa only [map_a, eq_intCast, smul_a', smul_eq_mul] using
      congrArg BinaryQuadraticForm.a hh_map
  have hhb : (h.b : ℚ) = s * (g.b : ℚ) := by
    simpa only [map_b, eq_intCast, smul_b', smul_eq_mul] using
      congrArg BinaryQuadraticForm.b hh_map
  have hhc : (h.c : ℚ) = s * (g.c : ℚ) := by
    simpa only [map_c, eq_intCast, smul_c', smul_eq_mul] using
      congrArg BinaryQuadraticForm.c hh_map
  have hs_eq_int : s = ((u * h.a + v * h.b + w * h.c : ℤ) : ℚ) := by
    have huvwQ : (u : ℚ) * g.a + (v : ℚ) * g.b + (w : ℚ) * g.c = 1 := by exact_mod_cast huvw
    push_cast
    calc s = s * ((u : ℚ) * g.a + (v : ℚ) * g.b + (w : ℚ) * g.c) := by rw [huvwQ, mul_one]
      _ = (u : ℚ) * (s * g.a) + (v : ℚ) * (s * g.b) + (w : ℚ) * (s * g.c) := by ring
      _ = (u : ℚ) * h.a + (v : ℚ) * h.b + (w : ℚ) * h.c := by rw [← hha, ← hhb, ← hhc]
  set kZ : ℤ := u * h.a + v * h.b + w * h.c
  have hkZ_pos : 0 < kZ := by
    have : (0 : ℚ) < (kZ : ℚ) := hs_eq_int ▸ hs_pos
    exact_mod_cast this
  have hh_eq : h = kZ • g := by
    ext
    · exact Int.cast_injective (α := ℚ) (by
        rw [smul_a', smul_eq_mul, Int.cast_mul, hha, hs_eq_int])
    · exact Int.cast_injective (α := ℚ) (by
        rw [smul_b', smul_eq_mul, Int.cast_mul, hhb, hs_eq_int])
    · exact Int.cast_injective (α := ℚ) (by
        rw [smul_c', smul_eq_mul, Int.cast_mul, hhc, hs_eq_int])
  rw [intBasisNormForm_def]
  change h.primPart = g
  rw [hh_eq, primPart_smul_of_isPrimitive g kZ hgp, Int.sign_eq_one_of_pos hkZ_pos, one_smul]

/-- **Cox Theorem 7.7 forward norm-form normalization**: let $I$ be an invertible fractional ideal
of $\mathcal{O}_{-n}$ ($n > 0$, $-n \equiv 0 \text{ or } 1 \pmod{4}$) spanned over $\mathbb{Z}$ by
$(\alpha, \beta)$ with positive orientation $\mathrm{im}(\alpha \bar{\beta}) < 0$. Then there exists
$q \in \mathbb{Q}_{>0}$ such that `basisNormForm α β = q • (intBasisNormForm α β).map ℚ`,
`intBasisNormForm α β` lies in `posDef n ⊓ primitiveForms (-n)`, and its proper equivalence class
maps under `posDefProperClassToPic n hn` to $\mathrm{mkPic}(I)$ (and when $I \le 1$, the scale $q$
equals $[\mathcal{O}_{-n} : I]$). -/
theorem cox_intBasisNormForm_spec (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (horient : (α * star β).im < 0) :
    ∃ (hf : intBasisNormForm α β ∈ posDef n ⊓ primitiveForms (-n)) (q : ℚ),
      0 < q ∧
      basisNormForm α β = q • (intBasisNormForm α β).map (Int.castRingHom ℚ) ∧
      posDefProperClassToPic n hn (Quotient.mk _ ⟨intBasisNormForm α β, hf⟩) =
        (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I ∧
      ((I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1 →
          q = (absNormIntegralIdeal (-n) hn I.val : ℚ)) := by
  let O := QuadraticOrder.numberFieldOrder (-n) hn
  obtain ⟨g₀, hg₀D, hg₀p, hg₀a, r, u, hr, hu, hI⟩ :=
    exists_pos_primitive_form_invertibleFractionalIdeal_eq (-n) hn I
  have hI_val : (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
      spanSingleton O.toSubalgebra⁰ (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
        g₀.fractionalIdeal (-n) hg₀D := by
    rw [hI, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal, hu]
  have hspan_g₀ (z : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) :
      z ∈ I.val ↔ ∃ x y : ℤ,
        x • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) +
          y • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n)) = z := by
    rw [hI_val, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, y, rfl⟩ := (mem_fractionalIdeal_iff g₀ (-n) hg₀D w).mp hw
      refine ⟨x, y, ?_⟩
      simp only [zsmul_eq_mul]
      ring
    · rintro ⟨x, y, rfl⟩
      refine ⟨x • (g₀.a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + y • g₀.idealGenerator (-n),
        (mem_fractionalIdeal_iff g₀ (-n) hg₀D _).mpr ⟨x, y, rfl⟩, ?_⟩
      simp only [zsmul_eq_mul]
      ring
  have hα_mem : α ∈ I.val := (hspan α).mpr ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
  have hβ_mem : β ∈ I.val := (hspan β).mpr ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
  obtain ⟨x, y, hxy⟩ := (hspan_g₀ α).mp hα_mem
  obtain ⟨z, w, hzw⟩ := (hspan_g₀ β).mp hβ_mem
  have hrga_mem : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a ∈ I.val :=
    (hspan_g₀ _).mpr ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
  have hrgβ_mem : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n) ∈ I.val :=
    (hspan_g₀ _).mpr ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
  obtain ⟨x', y', hx'y'⟩ := (hspan _).mp hrga_mem
  obtain ⟨z', w', hz'w'⟩ := (hspan _).mp hrgβ_mem
  have him_pair (u₁ u₂ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) (p q s t : ℤ) :
      ((p • u₁ + q • u₂) * star (s • u₁ + t • u₂)).im =
        ((p * t - q * s : ℤ) : ℚ) * (u₁ * star u₂).im := by
    simp only [zsmul_eq_mul, im_mul, re_add, im_add, re_mul, re_star, im_star, re_intCast,
      im_intCast, Int.cast_sub, Int.cast_mul]
    ring
  have him_g₀ :
      (((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) *
        star ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n))).im =
      -r ^ 2 * g₀.a / 2 := by
    simp only [im_mul, re_mul, re_ratCast, im_ratCast, re_intCast, im_intCast, re_star, im_star,
      idealGenerator_re, idealGenerator_im, Rat.cast_id]
    ring
  have him_αβ : (α * star β).im = -((x * w - y * z : ℤ) : ℚ) * r ^ 2 * g₀.a / 2 := by
    rw [← hxy, ← hzw, him_pair, him_g₀]
    ring
  have him_inv :
      (((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) *
        star ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n))).im =
      ((x' * w' - y' * z' : ℤ) : ℚ) * (α * star β).im := by
    rw [← hx'y', ← hz'w', him_pair]
  have hg₀aQ : (0 : ℚ) < g₀.a := by exact_mod_cast hg₀a
  have hscale_pos : (0 : ℚ) < r ^ 2 * g₀.a / 2 := by positivity
  have hdet_prod : (x' * w' - y' * z') * (x * w - y * z) = 1 := by
    have hprodQ : ((x' * w' - y' * z' : ℤ) : ℚ) * ((x * w - y * z : ℤ) : ℚ) = 1 := by
      have hcomb : -r ^ 2 * g₀.a / 2 =
          ((x' * w' - y' * z' : ℤ) : ℚ) * (-((x * w - y * z : ℤ) : ℚ) * r ^ 2 * g₀.a / 2) := by
        rw [← him_g₀, him_inv, him_αβ]
      apply mul_right_cancel₀ hscale_pos.ne'
      linarith
    exact_mod_cast hprodQ
  have hdet_pos : 0 < x * w - y * z := by
    have hposQ : (0 : ℚ) < ((x * w - y * z : ℤ) : ℚ) := by
      nlinarith [horient, him_αβ, hscale_pos]
    exact_mod_cast hposQ
  have hdet : x * w - y * z = 1 := Int.eq_one_of_mul_eq_one_left hdet_pos.le hdet_prod
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![w, z], ![y, x]], by rw [Matrix.det_fin_two_of]; linarith⟩
  let g : BinaryQuadraticForm ℤ := γ • g₀
  have hnorm_eq : basisNormForm α β = (r ^ 2 * g₀.a) • g.map (Int.castRingHom ℚ) := by
    rw [← hxy, ← hzw]
    have hfactor :
        x • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) +
          y • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n)) =
          (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
            (x • (g₀.a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + y • g₀.idealGenerator (-n)) ∧
        z • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) +
          w • ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n)) =
          (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
            (z • (g₀.a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + w • g₀.idealGenerator (-n)) := by
      constructor <;> simp only [zsmul_eq_mul] <;> ring
    rw [hfactor.1, hfactor.2, basisNormForm_mul_left,
      basisNormForm_zsmul_change (g₀.a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
        (g₀.idealGenerator (-n)) hdet,
      basisNormForm_idealGenerators g₀ (-n) hg₀D]
    have hNr : QuadraticAlgebra.norm (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = r ^ 2 := by
      rw [QuadraticAlgebra.norm_def, re_ratCast, im_ratCast, Rat.cast_id]
      ring
    rw [hNr, smul_comm (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) (g₀.a : ℚ),
      smul_map, smul_smul]
  have hgp : g.IsPrimitive := (isPrimitive_smul_iff g₀ γ).mpr hg₀p
  have hg₀_mem : g₀ ∈ posDef n ⊓ primitiveForms (-n) :=
    (mem_posDef_inf_primitiveForms n).mpr ⟨hg₀D, hg₀a, hg₀p⟩
  have hg_mem : g ∈ posDef n ⊓ primitiveForms (-n) :=
    (posDef n ⊓ primitiveForms (-n)).smul_mem γ hg₀_mem
  have hint_eq : intBasisNormForm α β = g :=
    intBasisNormForm_eq_of_basisNormForm_eq_pos_smul (by positivity) hgp hnorm_eq
  refine ⟨hint_eq ▸ hg_mem, r ^ 2 * g₀.a, by positivity, ?_, ?_, ?_⟩
  · rwa [hint_eq]
  · have hsub_eq : (⟨intBasisNormForm α β, hint_eq ▸ hg_mem⟩ :
        ↥(posDef n ⊓ primitiveForms (-n))) = γ • ⟨g₀, hg₀_mem⟩ :=
      Subtype.ext hint_eq
    have hpic_I : O.mkPic I =
        picClass (-n) hn ⟨g₀, (mem_primitiveForms (-n) g₀).mpr ⟨hg₀D, hg₀p⟩⟩ := by
      have hmap := congrArg (QuadraticOrder.numberFieldOrder (-n) hn).mkPic hI
      rw [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul] at hmap
      exact hmap.trans
        (picClass_def (-n) hn ⟨g₀, (mem_primitiveForms (-n) g₀).mpr ⟨hg₀D, hg₀p⟩⟩).symm
    rw [hsub_eq, posDefProperClassToPic_mk, hpic_I]
    exact picClass_smul (-n) hn γ ⟨g₀, (mem_primitiveForms (-n) g₀).mpr ⟨hg₀D, hg₀p⟩⟩
  · intro hle1
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp (hle1 hrgβ_mem)
    have hmemO :
        (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n) ∈
          QuadraticOrder.toSubalgebra (-n) hn :=
      (congrArg (fun S ↦
        (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n) ∈ S)
        (numberFieldOrder_toSubalgebra (-n) hn)).mp (hx₀ ▸ x₀.2)
    obtain ⟨m₁, kZ, hmk⟩ := (mem_toSubalgebra_iff (-n) hn _).mp hmemO
    have hr_eq : r = (kZ : ℚ) := by
      have him := congrArg QuadraticAlgebra.im hmk
      have h1 :
          ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n)).im = r / 2 := by
        simp only [im_mul, re_ratCast, im_ratCast, idealGenerator_re, idealGenerator_im,
          Rat.cast_id]
        ring
      have h2 :
          (m₁ • (1 : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + kZ • generator (-n)).im =
            (kZ : ℚ) / 2 := by
        simp only [im_add, zsmul_eq_mul, im_mul, re_intCast, im_intCast, re_one, im_one,
          generator_re, generator_im]
        ring
      linarith [him, h1, h2]
    have hkZ_pos : 0 < kZ := by
      have : (0 : ℚ) < (kZ : ℚ) := hr_eq ▸ hr
      exact_mod_cast this
    let k₀ : ℕ := kZ.toNat
    have hk₀_pos : 0 < k₀ := Int.lt_toNat.mpr hkZ_pos
    have hk₀_cast : (k₀ : ℤ) = kZ := Int.toNat_of_nonneg hkZ_pos.le
    have hr_nat : r = (k₀ : ℚ) := by rw [hr_eq, ← hk₀_cast]; simp
    have hI_val_k : (I.val : FractionalIdeal O.toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        spanSingleton O.toSubalgebra⁰ (k₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
          g₀.fractionalIdeal (-n) hg₀D := by
      rw [hI_val, hr_nat, Rat.cast_natCast]
    rw [hI_val_k, absNormIntegralIdeal_spanSingleton_natCast_mul (-n) hn hk₀_pos
      (fractionalIdeal_le_one g₀ (-n) hg₀D), absNormIntegralIdeal_fractionalIdeal g₀ (-n) hg₀D,
      hr_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, abs_of_pos hg₀a]

/-- For an oriented $\mathbb{Z}$-spanning pair $(\alpha, \beta)$ ($\mathrm{im}(\alpha \bar{\beta}) <
0$) of an invertible fractional ideal $I$ of $\mathcal{O}_{-n}$, `intBasisNormForm α β` is a
primitive positive definite binary quadratic form of discriminant $-n$. -/
theorem intBasisNormForm_mem_posDef_inf_primitiveForms (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (horient : (α * star β).im < 0) :
    intBasisNormForm α β ∈ posDef n ⊓ primitiveForms (-n) :=
  (cox_intBasisNormForm_spec n hn I hspan horient).1

/-- For an oriented $\mathbb{Z}$-spanning pair $(\alpha, \beta)$ of an invertible fractional ideal
$I$ of $\mathcal{O}_{-n}$, `posDefProperClassToPic` maps the proper class of
`intBasisNormForm α β` to $\mathrm{mkPic}(I)$. -/
theorem posDefProperClassToPic_intBasisNormForm (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (horient : (α * star β).im < 0) :
    posDefProperClassToPic n hn
      (Quotient.mk _
        ⟨intBasisNormForm α β,
          intBasisNormForm_mem_posDef_inf_primitiveForms n hn I hspan horient⟩) =
      (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I :=
  (cox_intBasisNormForm_spec n hn I hspan horient).2.choose_spec.2.2.1

/-- Under `posDefProperClassMulEquivPic n`, the proper class of `intBasisNormForm α β` equals
`(posDefProperClassMulEquivPic n).symm (O.mkPic I)`. -/
theorem posDefProperClass_intBasisNormForm_eq (n : ℕ) [NeZero n]
    [Fact ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)]
    (I : (QuadraticOrder.numberFieldOrder (-n) Fact.out).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (horient : (α * star β).im < 0) :
    (Quotient.mk _
      ⟨intBasisNormForm α β,
        intBasisNormForm_mem_posDef_inf_primitiveForms n Fact.out I hspan horient⟩ :
      PosDefProperClass n) =
      (posDefProperClassMulEquivPic n).symm
        ((QuadraticOrder.numberFieldOrder (-n) Fact.out).mkPic I) := by
  apply (posDefProperClassMulEquivPic n).injective
  rw [MulEquiv.apply_symm_apply, posDefProperClassMulEquivPic_apply]
  exact posDefProperClassToPic_intBasisNormForm n Fact.out I hspan horient

/-! ### 2. Invertible Integral Ideal Norm Representation Criteria -/

/-- **Primitive representation criterion via invertible integral ideals**: a positive integer
$m > 0$ is primitively represented by $f \in \mathrm{posDef}(n) \cap \mathrm{primitiveForms}(-n)$ if
and only if there exists an invertible integral $\mathcal{O}_{-n}$-ideal $I \subseteq
\mathcal{O}_{-n}$ in the Picard class of $f$ of norm $m$ not divisible by any rational integer
$k \ge 2$. -/
theorem exists_isCoprime_eval_eq_iff_exists_integral_invertibleIdeal (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (f : ↥(posDef n ⊓ primitiveForms (-n))) {m : ℕ} (_hm : 0 < m) :
    (∃ x y : ℤ, IsCoprime x y ∧ (f : BinaryQuadraticForm ℤ).eval x y = (m : ℤ)) ↔
      ∃ I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals,
        (I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
          (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1 ∧
        (∀ k : ℕ, 2 ≤ k → ¬ (I.val : FractionalIdeal
          (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
          (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤
            spanSingleton (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
              (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ∧
        (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
          posDefProperClassToPic n hn (Quotient.mk _ f) ∧
        absNormIntegralIdeal (-n) hn I.val = m := by
  let O := QuadraticOrder.numberFieldOrder (-n) hn
  obtain ⟨hfD, hfa, hfp⟩ := (mem_posDef_inf_primitiveForms n).mp f.2
  constructor
  · rintro ⟨x, y, hcop, heval⟩
    obtain ⟨γ, hγa⟩ := exists_smul_a_eq_eval (f : BinaryQuadraticForm ℤ) hcop
    set g : BinaryQuadraticForm ℤ := γ • (f : BinaryQuadraticForm ℤ)
    have hgD : g.discrim = -n := (discrim_smul γ _).trans hfD
    have hgp : g.IsPrimitive := (isPrimitive_smul_iff _ γ).mpr hfp
    have hga_eq : g.a = (m : ℤ) := hγa.trans heval
    let I : O.invertibleProperFractionalIdeals := g.invertibleFractionalIdeal (-n) hgD hgp
    refine ⟨I, ?_, ?_, ?_, ?_⟩
    · rw [coe_invertibleFractionalIdeal]
      exact fractionalIdeal_le_one g (-n) hgD
    · intro k hk2 hle_k
      have hβ_mem : g.idealGenerator (-n) ∈ I.val := by
        rw [coe_invertibleFractionalIdeal]
        exact idealGenerator_mem_fractionalIdeal g (-n) hgD
      have hmem_ss := FractionalIdeal.mem_spanSingleton (R := O.toSubalgebra)
        (S := O.toSubalgebra⁰) (P := QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
        (x := g.idealGenerator (-n)) (y := (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))
      obtain ⟨a, ha⟩ := hmem_ss.mp (hle_k hβ_mem)
      have haO : (a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ∈ QuadraticOrder.toSubalgebra (-n) hn :=
        (congrArg (fun S ↦ (a : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ∈ S)
          (numberFieldOrder_toSubalgebra (-n) hn)).mp a.2
      obtain ⟨u₀, v₀, huv₀⟩ := (mem_toSubalgebra_iff (-n) hn _).mp haO
      have him_eq : (1 : ℚ) / 2 = (k : ℚ) * ((v₀ : ℚ) / 2) := by
        have h1 :
            (a • (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)).im = (g.idealGenerator (-n)).im :=
          congrArg QuadraticAlgebra.im ha
        rw [Algebra.smul_def, Subalgebra.algebraMap_apply, huv₀] at h1
        simp only [im_mul, im_add, zsmul_eq_mul, re_intCast, im_intCast, re_one, im_one,
          generator_re, generator_im, re_natCast, im_natCast, idealGenerator_im] at h1
        linarith
      have hkv : (k : ℤ) * v₀ = 1 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        linarith
      have hk_unit : IsUnit (k : ℤ) := isUnit_iff_dvd_one.mpr ⟨v₀, hkv.symm⟩
      rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hk_unit
      omega
    · have hpic : (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
          picClass (-n) hn ⟨g, (mem_primitiveForms (-n) g).mpr ⟨hgD, hgp⟩⟩ :=
        (picClass_def (-n) hn ⟨g, (mem_primitiveForms (-n) g).mpr ⟨hgD, hgp⟩⟩).symm
      rw [hpic, posDefProperClassToPic_mk]
      exact picClass_smul (-n) hn γ ⟨f, (mem_primitiveForms (-n) f).mpr ⟨hfD, hfp⟩⟩
    · rw [coe_invertibleFractionalIdeal, absNormIntegralIdeal_fractionalIdeal g (-n) hgD, hga_eq,
        Int.natAbs_natCast]
  · rintro ⟨I, hI_le, hnot_div, hpic, hnorm⟩
    obtain ⟨g, hgD, hgp, k, u, hga, hk_pos, hu_k, hI_eq, hnorm_eq⟩ :=
      exists_nat_pos_invertibleFractionalIdeal_eq_of_le_one (-n) hn I hI_le
    have hk_eq_one : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      apply hnot_div k hk2
      have hval_eq : (I.val : FractionalIdeal O.toSubalgebra⁰
          (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
          spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
            g.fractionalIdeal (-n) hgD := by
        rw [hI_eq, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal, hu_k]
      rw [hval_eq]
      calc spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
              g.fractionalIdeal (-n) hgD
          ≤ spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * 1 :=
            mul_le_mul_right (fractionalIdeal_le_one g (-n) hgD) _
        _ = spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) := mul_one _
    have hga_eq : g.a = (m : ℤ) := by
      rw [hk_eq_one, one_pow, one_mul] at hnorm_eq
      have : g.a.natAbs = m := hnorm_eq.symm.trans hnorm
      omega
    have hpic_eq :
        picClass (-n) hn ⟨f, (mem_primitiveForms (-n) f).mpr ⟨hfD, hfp⟩⟩ =
          picClass (-n) hn ⟨g, (mem_primitiveForms (-n) g).mpr ⟨hgD, hgp⟩⟩ := by
      have hmap := congrArg O.mkPic hI_eq
      rw [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul] at hmap
      rw [← posDefProperClassToPic_mk n hn f, ← hpic, hmap, picClass_def]
    obtain ⟨γ, hγ⟩ := (picClass_eq_picClass_iff_of_neg (-n) hn
      (by simpa using NeZero.pos n) hfa hga).mp hpic_eq
    have hγ_val : γ • (f : BinaryQuadraticForm ℤ) = g := congrArg Subtype.val hγ
    refine ⟨γ 1 1, -γ 1 0, ?_, ?_⟩
    · refine ⟨γ 0 0, γ 0 1, ?_⟩
      have hdet := (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans γ.prop
      linarith
    · calc (f : BinaryQuadraticForm ℤ).eval (γ 1 1) (-γ 1 0)
          = (γ • (f : BinaryQuadraticForm ℤ)).eval 1 0 := by rw [eval_smul]; simp
        _ = g.a := by rw [hγ_val, eval_one_zero]
        _ = (m : ℤ) := hga_eq

/-- **General invertible integral ideal norm representation criterion (`Cox11` / Lemma 5.1)**: for
**every** positive integer $m > 0$ (squarefree or not) and every primitive positive definite form
$f \in \mathrm{posDef}(n) \cap \mathrm{primitiveForms}(-n)$, $f$ represents $m$ over $\mathbb{Z}$
if and only if there exists an integral invertible $\mathcal{O}_{-n}$-ideal $I \subseteq
\mathcal{O}_{-n}$ in the Picard class of $f$ of absolute norm $[\mathcal{O}_{-n} : I] = m$. -/
theorem exists_eval_eq_iff_exists_integral_invertibleIdeal (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (f : ↥(posDef n ⊓ primitiveForms (-n))) {m : ℕ} (hm : 0 < m) :
    (∃ x y : ℤ, (f : BinaryQuadraticForm ℤ).eval x y = (m : ℤ)) ↔
      ∃ I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals,
        (I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
          (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1 ∧
        (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
          posDefProperClassToPic n hn (Quotient.mk _ f) ∧
        absNormIntegralIdeal (-n) hn I.val = m := by
  let O := QuadraticOrder.numberFieldOrder (-n) hn
  obtain ⟨hfD, hfa, hfp⟩ := (mem_posDef_inf_primitiveForms n).mp f.2
  constructor
  · rintro ⟨x, y, heval⟩
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2, eval_def] at heval
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at heval
      exact hm.ne' (Nat.cast_eq_zero.mp heval.symm)
    obtain ⟨u₀, v₀, hcop, _, _, hscale⟩ :=
      exists_isCoprime_eval_eq_gcd_sq_mul (f : BinaryQuadraticForm ℤ) x y hne
    set k : ℕ := Int.gcd x y
    have hk_pos : 0 < k := by
      rcases hne with hx | hy
      · exact Int.gcd_pos_of_ne_zero_left y hx
      · exact Int.gcd_pos_of_ne_zero_right x hy
    obtain ⟨γ, hγa⟩ := exists_smul_a_eq_eval (f : BinaryQuadraticForm ℤ) hcop
    set g : BinaryQuadraticForm ℤ := γ • (f : BinaryQuadraticForm ℤ)
    have hgD : g.discrim = -n := (discrim_smul γ _).trans hfD
    have hgp : g.IsPrimitive := (isPrimitive_smul_iff _ γ).mpr hfp
    have hg_mem : g ∈ posDef n ⊓ primitiveForms (-n) := (posDef n ⊓ primitiveForms (-n)).smul_mem
      γ f.2
    have hga_pos : 0 < g.a := ((mem_posDef_inf_primitiveForms n).mp hg_mem).2.1
    have hmk_eq : (m : ℤ) = (k : ℤ) ^ 2 * g.a := by
      rw [← heval, hscale, hγa]
    have hk_unit : (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    let uk : (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)ˣ := Units.mk0 _ hk_unit
    let I : O.invertibleProperFractionalIdeals :=
      toPrincipalIdeal _ _ uk * g.invertibleFractionalIdeal (-n) hgD hgp
    have hI_val : (I.val : FractionalIdeal O.toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
          g.fractionalIdeal (-n) hgD := by
      rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, coe_invertibleFractionalIdeal]
    refine ⟨I, ?_, ?_, ?_⟩
    · rw [hI_val]
      intro z hz
      obtain ⟨w, hw, rfl⟩ := (FractionalIdeal.mem_singleton_mul (R := O.toSubalgebra)).mp hz
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp
        (fractionalIdeal_le_one g (-n) hgD hw)
      apply (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mpr
      refine ⟨⟨(k : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * w, ?_⟩, rfl⟩
      exact O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem k) (ha ▸ a.2)
    · rw [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul, posDefProperClassToPic_mk,
        ← picClass_def (-n) hn ⟨g, (mem_primitiveForms (-n) g).mpr ⟨hgD, hgp⟩⟩]
      exact picClass_smul (-n) hn γ ⟨f, (mem_primitiveForms (-n) f).mpr ⟨hfD, hfp⟩⟩
    · rw [hI_val, absNormIntegralIdeal_spanSingleton_natCast_mul (-n) hn hk_pos
        (fractionalIdeal_le_one g (-n) hgD), absNormIntegralIdeal_fractionalIdeal g (-n) hgD]
      exact Int.natCast_inj.mp (by push_cast; rw [abs_of_pos hga_pos, ← hmk_eq])
  · rintro ⟨I, hI_le, hpic, hnorm⟩
    obtain ⟨g, hgD, hgp, k, u, hga, hk_pos, _, hI_eq, hnorm_eq⟩ :=
      exists_nat_pos_invertibleFractionalIdeal_eq_of_le_one (-n) hn I hI_le
    have hpic_eq :
        picClass (-n) hn ⟨f, (mem_primitiveForms (-n) f).mpr ⟨hfD, hfp⟩⟩ =
          picClass (-n) hn ⟨g, (mem_primitiveForms (-n) g).mpr ⟨hgD, hgp⟩⟩ := by
      have hmap := congrArg O.mkPic hI_eq
      rw [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul] at hmap
      rw [← posDefProperClassToPic_mk n hn f, ← hpic, hmap, picClass_def]
    obtain ⟨γ, hγ⟩ := (picClass_eq_picClass_iff_of_neg (-n) hn
      (by simpa using NeZero.pos n) hfa hga).mp hpic_eq
    have hγ_val : γ • (f : BinaryQuadraticForm ℤ) = g := congrArg Subtype.val hγ
    refine ⟨(k : ℤ) * γ 1 1, (k : ℤ) * (-γ 1 0), ?_⟩
    rw [eval_mul_args]
    have hf_eval : (f : BinaryQuadraticForm ℤ).eval (γ 1 1) (-γ 1 0) = g.a := by
      calc (f : BinaryQuadraticForm ℤ).eval (γ 1 1) (-γ 1 0)
          = (γ • (f : BinaryQuadraticForm ℤ)).eval 1 0 := by rw [eval_smul]; simp
        _ = g.a := by rw [hγ_val, eval_one_zero]
    rw [hf_eval, ← hnorm, hnorm_eq, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs,
      abs_of_pos hga]

/-- **Squarefree invertible-ideal norm representation specialization**: when $m \in \mathbb{N}$ is
squarefree, $f \in \mathrm{posDef}(n) \cap \mathrm{primitiveForms}(-n)$ represents $m$ (and every
such representation is automatically primitive) if and only if $m$ is the absolute norm of an
integral invertible $\mathcal{O}_{-n}$-ideal in the Picard class of $f$. -/
theorem exists_eval_eq_iff_exists_integral_invertibleIdeal_of_squarefree (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (f : ↥(posDef n ⊓ primitiveForms (-n))) {m : ℕ} (hsf : Squarefree m) :
    (∃ x y : ℤ, (f : BinaryQuadraticForm ℤ).eval x y = (m : ℤ)) ↔
      ∃ I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals,
        (I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
          (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1 ∧
        (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
          posDefProperClassToPic n hn (Quotient.mk _ f) ∧
        absNormIntegralIdeal (-n) hn I.val = m :=
  exists_eval_eq_iff_exists_integral_invertibleIdeal n hn f (Nat.pos_of_ne_zero hsf.ne_zero)

/-! ### 3. Constructive Coordinate Extraction from Ideal Generators -/

/-- **Constructive rational-axis orientation** (`rationalAxisPair`): given $\alpha, \beta \in
\mathbb{Q}(\sqrt{D})$, uses a unimodular integer combination (`Int.gcdA`, `Int.gcdB`) of the
cleared imaginary coordinates $\mathrm{im}(\alpha), \mathrm{im}(\beta)$ to produce a $\mathbb{Z}$-
equivalent pair $(\alpha_0, \beta_0)$ whose first generator is rational ($\mathrm{im}(\alpha_0) =
0$), flipping signs to ensure $\mathrm{re}(\alpha_0) > 0$ and $\mathrm{im}(\beta_0) > 0$ whenever
$\alpha, \beta$ are $\mathbb{Q}$-linearly independent. -/
def rationalAxisPair {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    QuadraticAlgebra ℚ (D : ℚ) 0 × QuadraticAlgebra ℚ (D : ℚ) 0 :=
  let d : ℕ := α.im.den.lcm β.im.den
  let A : ℤ := ((d : ℚ) * α.im).num
  let B : ℤ := ((d : ℚ) * β.im).num
  let g : ℤ := Int.gcd A B
  let u : ℤ := if g = 0 then 1 else B / g
  let v : ℤ := if g = 0 then 0 else -(A / g)
  let p : ℤ := if g = 0 then 0 else Int.gcdA A B
  let q : ℤ := if g = 0 then 1 else Int.gcdB A B
  let α₁ := u • α + v • β
  let β₁ := p • α + q • β
  (if 0 ≤ α₁.re then α₁ else -α₁, if 0 ≤ β₁.im then β₁ else -β₁)

/-- Definitional formula for `rationalAxisPair`. -/
theorem rationalAxisPair_def {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    rationalAxisPair α β =
      (let d : ℕ := α.im.den.lcm β.im.den
       let A : ℤ := ((d : ℚ) * α.im).num
       let B : ℤ := ((d : ℚ) * β.im).num
       let g : ℤ := Int.gcd A B
       let u : ℤ := if g = 0 then 1 else B / g
       let v : ℤ := if g = 0 then 0 else -(A / g)
       let p : ℤ := if g = 0 then 0 else Int.gcdA A B
       let q : ℤ := if g = 0 then 1 else Int.gcdB A B
       let α₁ := u • α + v • β
       let β₁ := p • α + q • β
       (if 0 ≤ α₁.re then α₁ else -α₁, if 0 ≤ β₁.im then β₁ else -β₁)) := by
  rw [rationalAxisPair]

/-- When both generators are purely rational ($\mathrm{im}\,\alpha = \mathrm{im}\,\beta = 0$),
`rationalAxisPair` preserves `α` (up to sign) and `β` (up to sign). -/
@[simp, grind =]
theorem rationalAxisPair_zero_left {D : ℤ} :
    rationalAxisPair (0 : QuadraticAlgebra ℚ (D : ℚ) 0) 0 = (0, 0) := by
  rw [rationalAxisPair_def]
  simp

/-- **Constructive coordinate extraction** (`extractReprCoords`): given an integral binary quadratic
form $f$, two elements $\alpha, \beta \in \mathbb{Q}(\sqrt{D})$, and a target norm $m \in
\mathbb{N}$, reduces $(\alpha, \beta)$ via `rationalAxisPair` to a positive rational-axis basis
$(\alpha_0, \beta_0)$ ($\alpha_0 \in \mathbb{Q}_{>0}$, $\mathrm{im}(\beta_0) > 0$), forms the
primitive positive-definite norm form $g = \mathrm{intBasisNormForm}(\alpha_0, \beta_0)$ (whose
leading coefficient is $a_g = m / k^2$ with $k = \lfloor \sqrt{m / |a_g|} \rfloor$), computes the
constructive Gauss reduction matrix $\gamma = \gamma_{\mathrm{red}}(g)^{-1}
\gamma_{\mathrm{red}}(f) \in \mathrm{SL}_2(\mathbb{Z})$ carrying $f$ to $g$, and outputs
$(k \gamma_{1,1}, -k \gamma_{1,0}) \in \mathbb{Z} \times \mathbb{Z}$. -/
def extractReprCoords {D : ℤ} (f : BinaryQuadraticForm ℤ)
    (α β : QuadraticAlgebra ℚ (D : ℚ) 0) (m : ℕ) : ℤ × ℤ :=
  let pair := rationalAxisPair α β
  let g := intBasisNormForm pair.1 pair.2
  let γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹ * f.gaussReduceMatrix
  let k : ℕ := (m / g.a.natAbs).sqrt
  ((k : ℤ) * γ 1 1, -(k : ℤ) * γ 1 0)

/-- Definitional formula for `extractReprCoords`. -/
theorem extractReprCoords_def {D : ℤ} (f : BinaryQuadraticForm ℤ)
    (α β : QuadraticAlgebra ℚ (D : ℚ) 0) (m : ℕ) :
    extractReprCoords f α β m =
      (let pair := rationalAxisPair α β
       let g := intBasisNormForm pair.1 pair.2
       let γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹ * f.gaussReduceMatrix
       let k : ℕ := (m / g.a.natAbs).sqrt
       ((k : ℤ) * γ 1 1, -(k : ℤ) * γ 1 0)) := by
  rw [extractReprCoords]

/-- At target norm `m = 0`, `extractReprCoords` returns `(0, 0)`. -/
@[simp, grind =]
theorem extractReprCoords_zero {D : ℤ} (f : BinaryQuadraticForm ℤ)
    (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    extractReprCoords f α β 0 = (0, 0) := by
  rw [extractReprCoords_def]
  simp

private theorem rationalAxisPair_span_and_orient {D : ℤ}
    {α β : QuadraticAlgebra ℚ (D : ℚ) 0} (him_ne : (α * star β).im ≠ 0) :
    let pair := rationalAxisPair α β
    (∀ z, (∃ x y : ℤ, x • α + y • β = z) ↔ ∃ x y : ℤ, x • pair.1 + y • pair.2 = z) ∧
      0 < pair.1.re ∧ pair.1.im = 0 ∧ 0 < pair.2.im ∧ (pair.1 * star pair.2).im < 0 := by
  set d : ℕ := α.im.den.lcm β.im.den
  have hd_pos : 0 < d := Nat.lcm_pos α.im.den_pos β.im.den_pos
  have hdQ_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hclear (r : ℚ) (hden : r.den ∣ d) : (((d : ℚ) * r).num : ℚ) = (d : ℚ) * r := by
    apply Rat.intCast_num_of_den_eq_one
    obtain ⟨m, hm⟩ := hden
    have hr : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have hcast : ((d : ℚ) * r) = ((r.num * (m : ℤ) : ℤ) : ℚ) := by
      rw [hm]; push_cast; linear_combination (m : ℚ) * hr
    rw [hcast]; exact Rat.den_intCast _
  set A : ℤ := ((d : ℚ) * α.im).num
  set B : ℤ := ((d : ℚ) * β.im).num
  have hA : (A : ℚ) = (d : ℚ) * α.im := hclear α.im (Nat.dvd_lcm_left _ _)
  have hB : (B : ℚ) = (d : ℚ) * β.im := hclear β.im (Nat.dvd_lcm_right _ _)
  have hg_ne : (Int.gcd A B : ℤ) ≠ 0 := by
    intro hg0
    have hgN : Int.gcd A B = 0 := by exact_mod_cast hg0
    have hAB0 : A = 0 ∧ B = 0 := Int.gcd_eq_zero_iff.mp hgN
    have hα0 : α.im = 0 := mul_left_cancel₀ hdQ_ne (by
      rw [← hA, hAB0.1, Int.cast_zero, mul_zero])
    have hβ0 : β.im = 0 := mul_left_cancel₀ hdQ_ne (by
      rw [← hB, hAB0.2, Int.cast_zero, mul_zero])
    apply him_ne
    simp [im_mul, hα0, hβ0]
  set g : ℤ := (Int.gcd A B : ℤ)
  set u : ℤ := B / g
  set v : ℤ := -(A / g)
  set p : ℤ := Int.gcdA A B
  set q : ℤ := Int.gcdB A B
  have hgu : g * u = B := Int.mul_ediv_cancel' (Int.gcd_dvd_right A B)
  have hgv : g * v = -A := by
    have := Int.mul_ediv_cancel' (Int.gcd_dvd_left A B)
    dsimp only [v]; linarith
  have hbez : A * p + B * q = g := (Int.gcd_eq_gcd_ab A B).symm
  have hdet : u * q - v * p = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc g * (u * q - v * p) = (g * u) * q - (g * v) * p := by ring
      _ = B * q - (-A) * p := by rw [hgu, hgv]
      _ = A * p + B * q := by ring
      _ = g * 1 := by rw [hbez, mul_one]
  set α₁ := u • α + v • β
  set β₁ := p • α + q • β
  have hspan₁ (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
      (∃ x y : ℤ, x • α + y • β = z) ↔ ∃ x y : ℤ, x • α₁ + y • β₁ = z := by
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨q * x - p * y, -v * x + u * y, ?_⟩
      have h1 : (q * x - p * y) * u + (-v * x + u * y) * p = x := by linear_combination x * hdet
      have h2 : (q * x - p * y) * v + (-v * x + u * y) * q = y := by linear_combination y * hdet
      calc (q * x - p * y) • α₁ + (-v * x + u * y) • β₁
          = ((q * x - p * y) * u + (-v * x + u * y) * p) • α +
            ((q * x - p * y) * v + (-v * x + u * y) * q) • β := by
              dsimp only [α₁, β₁]; module
        _ = x • α + y • β := by rw [h1, h2]
    · rintro ⟨x, y, rfl⟩
      exact ⟨x * u + y * p, x * v + y * q, by dsimp only [α₁, β₁]; module⟩
  have hα₁_im : α₁.im = 0 := by
    have hguQ : (g : ℚ) * (u : ℚ) = (B : ℚ) := by exact_mod_cast hgu
    have hgvQ : (g : ℚ) * (v : ℚ) = -(A : ℚ) := by exact_mod_cast hgv
    have him1 : α₁.im = (u : ℚ) * α.im + (v : ℚ) * β.im := by
      simp [α₁, zsmul_eq_mul]
    have hmul : (d : ℚ) * (g : ℚ) * α₁.im = 0 := by
      calc (d : ℚ) * (g : ℚ) * α₁.im
          = (u : ℚ) * ((g : ℚ) * ((d : ℚ) * α.im)) +
              (v : ℚ) * ((g : ℚ) * ((d : ℚ) * β.im)) := by rw [him1]; ring
        _ = (u : ℚ) * ((g : ℚ) * (A : ℚ)) + (v : ℚ) * ((g : ℚ) * (B : ℚ)) := by rw [hA, hB]
        _ = ((g : ℚ) * (v : ℚ)) * (B : ℚ) + ((g : ℚ) * (u : ℚ)) * (A : ℚ) := by ring
        _ = (-(A : ℚ)) * (B : ℚ) + (B : ℚ) * (A : ℚ) := by rw [hgvQ, hguQ]
        _ = 0 := by ring
    have hdg_ne : (d : ℚ) * (g : ℚ) ≠ 0 := mul_ne_zero hdQ_ne (Int.cast_ne_zero.mpr hg_ne)
    exact (mul_eq_zero.mp hmul).resolve_left hdg_ne
  have him_α₁β₁ : (α₁ * star β₁).im = (α * star β).im := by
    have hpair : (α₁ * star β₁).im = ((u * q - v * p : ℤ) : ℚ) * (α * star β).im := by
      dsimp only [α₁, β₁]
      simp only [zsmul_eq_mul, im_mul, re_add, im_add, re_mul, re_star, im_star, re_intCast,
        im_intCast, Int.cast_sub, Int.cast_mul]
      ring
    rw [hpair, hdet, Int.cast_one, one_mul]
  have hprod_ne : α₁.re * β₁.im ≠ 0 := by
    have hexp : (α₁ * star β₁).im = -α₁.re * β₁.im := by
      simp [im_mul, hα₁_im]
    intro h0
    apply him_ne
    rw [← him_α₁β₁, hexp]
    linarith
  have hα₁_re_ne : α₁.re ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hβ₁_im_ne : β₁.im ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hpair_eq : rationalAxisPair α β =
      (if 0 ≤ α₁.re then α₁ else -α₁, if 0 ≤ β₁.im then β₁ else -β₁) := by
    rw [rationalAxisPair_def]
    simp only [d, A, B, g, hg_ne, ↓reduceIte, u, v, p, q, α₁, β₁]
  dsimp only
  rw [hpair_eq]
  set α₀ := if 0 ≤ α₁.re then α₁ else -α₁
  set β₀ := if 0 ≤ β₁.im then β₁ else -β₁
  have hα0_im : α₀.im = 0 := by dsimp only [α₀]; split_ifs <;> simp [hα₁_im]
  have hα0_re : 0 < α₀.re := by
    dsimp only [α₀]; split_ifs with h1
    · exact lt_of_le_of_ne h1 hα₁_re_ne.symm
    · simp [lt_of_not_ge h1]
  have hβ0_im : 0 < β₀.im := by
    dsimp only [β₀]; split_ifs with h2
    · exact lt_of_le_of_ne h2 hβ₁_im_ne.symm
    · simp [lt_of_not_ge h2]
  refine ⟨fun z ↦ (hspan₁ z).trans ?_, hα0_re, hα0_im, hβ0_im, ?_⟩
  · constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨if 0 ≤ α₁.re then x else -x, if 0 ≤ β₁.im then y else -y, ?_⟩
      congr 1 <;> dsimp only [α₀, β₀] <;> split_ifs <;> simp
    · rintro ⟨x, y, rfl⟩
      refine ⟨if 0 ≤ α₁.re then x else -x, if 0 ≤ β₁.im then y else -y, ?_⟩
      congr 1 <;> dsimp only [α₀, β₀] <;> split_ifs <;> simp
  · have hexp : (α₀ * star β₀).im = -α₀.re * β₀.im := by
      simp [im_mul, hα0_im]
    rw [hexp]
    nlinarith

/-- **Correctness of constructive coordinate extraction**: if $f \in \mathrm{posDef}(n) \cap
\mathrm{primitiveForms}(-n)$ and $(\alpha, \beta)$ spans an integral invertible
$\mathcal{O}_{-n}$-ideal $I \subseteq \mathcal{O}_{-n}$ over $\mathbb{Z}$ in the Picard class of $f$
with $[\mathcal{O}_{-n} : I] = m$, then `extractReprCoords f.1 α β m` produces an explicit integer
pair $(x, y)$ satisfying $f(x, y) = m$ (for all $m \in \mathbb{N}$, squarefree or not). -/
theorem eval_extractReprCoords (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (f : ↥(posDef n ⊓ primitiveForms (-n)))
    (I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (hI_le : (I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
      (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1)
    (hpic : (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
      posDefProperClassToPic n hn (Quotient.mk _ f))
    {m : ℕ} (hnorm : absNormIntegralIdeal (-n) hn I.val = m) :
    let p := extractReprCoords (f : BinaryQuadraticForm ℤ) α β m
    (f : BinaryQuadraticForm ℤ).eval p.1 p.2 = (m : ℤ) := by
  let O := QuadraticOrder.numberFieldOrder (-n) hn
  have him_ne : (α * star β).im ≠ 0 := by
    obtain ⟨g₀, hg₀D, _, hg₀a, r, u, hr, hu, hI⟩ :=
      exists_pos_primitive_form_invertibleFractionalIdeal_eq (-n) hn I
    have hI_val : (I.val : FractionalIdeal O.toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        spanSingleton O.toSubalgebra⁰ (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) *
          g₀.fractionalIdeal (-n) hg₀D := by
      rw [hI, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal, hu]
    have hrga : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a ∈ I.val := by
      rw [hI_val]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
        (a_mem_fractionalIdeal g₀ (-n) hg₀D)
    have hrgβ : (r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n) ∈ I.val := by
      rw [hI_val]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
        (idealGenerator_mem_fractionalIdeal g₀ (-n) hg₀D)
    obtain ⟨x', y', hx'y'⟩ := (hspan _).mp hrga
    obtain ⟨z', w', hz'w'⟩ := (hspan _).mp hrgβ
    intro h0
    have hlhs :
        (((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) *
          star ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n))).im =
          -r ^ 2 * g₀.a / 2 := by
      simp only [im_mul, re_mul, re_ratCast, im_ratCast, re_intCast, im_intCast, re_star, im_star,
        idealGenerator_re, idealGenerator_im, Rat.cast_id]
      ring
    have hrhs :
        (((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.a) *
          star ((r : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) * g₀.idealGenerator (-n))).im =
          ((x' * w' - y' * z' : ℤ) : ℚ) * (α * star β).im := by
      rw [← hx'y', ← hz'w']
      simp only [zsmul_eq_mul, im_mul, re_add, im_add, re_mul, re_star, im_star, re_intCast,
        im_intCast, Int.cast_sub, Int.cast_mul]
      ring
    have hg₀aQ : (0 : ℚ) < g₀.a := by exact_mod_cast hg₀a
    have hpos : (0 : ℚ) < r ^ 2 * g₀.a / 2 := by positivity
    rw [h0, mul_zero] at hrhs
    linarith
  obtain ⟨hspan_eq, hα0_re, hα0_im, hβ0_im, horient0⟩ := rationalAxisPair_span_and_orient him_ne
  set pair := rationalAxisPair α β
  have hspan0 (z : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) :
      z ∈ I.val ↔ ∃ x y : ℤ, x • pair.1 + y • pair.2 = z :=
    (hspan z).trans (hspan_eq z)
  obtain ⟨hg_mem, q, hq_pos, hq_form, hpic_g, hq_norm⟩ :=
    cox_intBasisNormForm_spec n hn I hspan0 horient0
  set g := intBasisNormForm pair.1 pair.2
  obtain ⟨hgD, hga, hgp⟩ := (mem_posDef_inf_primitiveForms n).mp hg_mem
  obtain ⟨hfD, hfa, hfp⟩ := (mem_posDef_inf_primitiveForms n).mp f.2
  have hα0_mem : pair.1 ∈ I.val :=
    (hspan0 pair.1).mpr ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp (hI_le hα0_mem)
  have hα0_O : pair.1 ∈ QuadraticOrder.toSubalgebra (-n) hn :=
    (congrArg (fun S ↦ pair.1 ∈ S) (numberFieldOrder_toSubalgebra (-n) hn)).mp (hx₀ ▸ x₀.2)
  obtain ⟨A₀, B₀, hAB₀⟩ := (mem_toSubalgebra_iff (-n) hn _).mp hα0_O
  have hB₀ : B₀ = 0 := by
    have him := congrArg QuadraticAlgebra.im hAB₀
    rw [hα0_im] at him
    have hrhs :
        (A₀ • (1 : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + B₀ • generator (-n)).im =
          (B₀ : ℚ) / 2 := by
      simp only [im_add, zsmul_eq_mul, im_mul, re_intCast, im_intCast, re_one, im_one,
        generator_re, generator_im]
      ring
    have hB₀Q : (B₀ : ℚ) = 0 := by linarith [him, hrhs]
    exact_mod_cast hB₀Q
  have hα0_eq_int : pair.1 = (A₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) := by
    rw [hAB₀, hB₀, zero_smul, add_zero, zsmul_one]
  have hA₀_pos : 0 < A₀ := by
    have hre : (0 : ℚ) < ((A₀ : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)).re := hα0_eq_int ▸ hα0_re
    rw [re_intCast] at hre
    exact_mod_cast hre
  have hq_eq_m : q = (m : ℚ) := by
    rw [hq_norm hI_le, hnorm]
  have ha_rel : (A₀ : ℚ) ^ 2 = (m : ℚ) * (g.a : ℚ) := by
    have ha_q := congrArg BinaryQuadraticForm.a hq_form
    simp only [basisNormForm_a, smul_a', map_a, eq_intCast, smul_eq_mul, hq_eq_m] at ha_q
    have hNα0 : QuadraticAlgebra.norm pair.1 = (A₀ : ℚ) ^ 2 := by
      rw [hα0_eq_int, QuadraticAlgebra.norm_def, re_intCast, im_intCast]
      ring
    rwa [hNα0] at ha_q
  have ha_relZ : A₀ ^ 2 = (m : ℤ) * g.a := by exact_mod_cast ha_rel
  have hdisc_lhs : (basisNormForm pair.1 pair.2).discrim =
      -4 * (n : ℚ) * (A₀ : ℚ) ^ 2 * pair.2.im ^ 2 := by
    rw [discrim_basisNormForm]
    have him0 : (pair.1 * star pair.2).im = -(A₀ : ℚ) * pair.2.im := by
      rw [hα0_eq_int]
      simp only [im_mul, re_intCast, im_intCast, re_star, im_star]
      ring
    rw [him0]
    push_cast
    ring
  have hdisc_rhs : (basisNormForm pair.1 pair.2).discrim = -(m : ℚ) ^ 2 * (n : ℚ) := by
    rw [hq_form, hq_eq_m, discrim_smul', discrim_map, hgD]
    simp only [eq_intCast, Int.cast_neg, Int.cast_natCast]
    ring
  have hm_posQ : (0 : ℚ) < (m : ℚ) := hq_eq_m ▸ hq_pos
  have h2A_im_sq : (2 * (A₀ : ℚ) * pair.2.im) ^ 2 = (m : ℚ) ^ 2 := by
    have hnQ_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    apply mul_left_cancel₀ hnQ_ne
    linarith [hdisc_lhs, hdisc_rhs]
  have h2A_im : 2 * (A₀ : ℚ) * pair.2.im = (m : ℚ) := by
    have hpos_lhs : 0 < 2 * (A₀ : ℚ) * pair.2.im :=
      mul_pos (mul_pos (by norm_num) (by exact_mod_cast hA₀_pos)) hβ0_im
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp h2A_im_sq, hpos_lhs, hm_posQ]
  have hβ0_mem : pair.2 ∈ I.val :=
    (hspan0 pair.2).mpr ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩
  obtain ⟨y₀, hy₀⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp (hI_le hβ0_mem)
  have hβ0_O : pair.2 ∈ QuadraticOrder.toSubalgebra (-n) hn :=
    (congrArg (fun S ↦ pair.2 ∈ S) (numberFieldOrder_toSubalgebra (-n) hn)).mp (hy₀ ▸ y₀.2)
  obtain ⟨C₀, kZ, hCkZ⟩ := (mem_toSubalgebra_iff (-n) hn _).mp hβ0_O
  have h2im_eq : 2 * pair.2.im = (kZ : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hCkZ
    have hrhs :
        (C₀ • (1 : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) + kZ • generator (-n)).im =
          (kZ : ℚ) / 2 := by
      simp only [im_add, zsmul_eq_mul, im_mul, re_intCast, im_intCast, re_one, im_one,
        generator_re, generator_im]
      ring
    linarith [him, hrhs]
  have hkZ_pos : 0 < kZ := by
    have : (0 : ℚ) < (kZ : ℚ) := by linarith [hβ0_im, h2im_eq]
    exact_mod_cast this
  have hm_eq_Ak : (m : ℤ) = A₀ * kZ := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith [h2A_im, congrArg ((A₀ : ℚ) * ·) h2im_eq]
  have hA₀_eq : A₀ = kZ * g.a := by
    apply mul_left_cancel₀ hA₀_pos.ne'
    calc A₀ * A₀ = A₀ ^ 2 := (sq A₀).symm
      _ = (m : ℤ) * g.a := ha_relZ
      _ = A₀ * (kZ * g.a) := by rw [hm_eq_Ak]; ring
  have hm_eq_k2a : (m : ℤ) = kZ ^ 2 * g.a := by
    rw [hm_eq_Ak, hA₀_eq]
    ring
  let k₀ : ℕ := kZ.toNat
  have hk₀_cast : (k₀ : ℤ) = kZ := Int.toNat_of_nonneg hkZ_pos.le
  have hm_nat : m = k₀ ^ 2 * g.a.natAbs :=
    Int.natCast_inj.mp (by push_cast; rw [hk₀_cast, abs_of_pos hga, hm_eq_k2a])
  have hk_sqrt : (m / g.a.natAbs).sqrt = k₀ := by
    have hga_nat_pos : 0 < g.a.natAbs := Int.natAbs_pos.mpr hga.ne'
    rw [hm_nat, Nat.mul_div_cancel _ hga_nat_pos, sq, Nat.sqrt_eq]
  have hclass_eq : (Quotient.mk _ ⟨g, hg_mem⟩ : PosDefProperClass n) = Quotient.mk _ f :=
    posDefProperClassToPic_injective n hn (hpic_g.trans hpic)
  obtain ⟨δ, hδ⟩ := mem_orbit_iff.mp (Quotient.exact hclass_eq)
  have hδ_val : δ • (f : BinaryQuadraticForm ℤ) = g := congrArg Subtype.val hδ
  have hred_eq : g.gaussReduce = (f : BinaryQuadraticForm ℤ).gaussReduce := by
    rw [← hδ_val, gaussReduce_smul hfa (by have := NeZero.pos n; omega)]
  set γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹ * (f : BinaryQuadraticForm ℤ).gaussReduceMatrix
  have hγ_smul : γ • (f : BinaryQuadraticForm ℤ) = g := by
    dsimp only [γ]
    rw [mul_smul, ← gaussReduce_eq_smul, ← hred_eq, gaussReduce_eq_smul, inv_smul_smul]
  dsimp only
  rw [extractReprCoords_def]
  dsimp only [pair, g]
  rw [hk_sqrt, show -(k₀ : ℤ) * γ 1 0 = (k₀ : ℤ) * (-γ 1 0) by ring, eval_mul_args]
  have hf_eval : (f : BinaryQuadraticForm ℤ).eval (γ 1 1) (-γ 1 0) = g.a := by
    calc (f : BinaryQuadraticForm ℤ).eval (γ 1 1) (-γ 1 0)
        = (γ • (f : BinaryQuadraticForm ℤ)).eval 1 0 := by rw [eval_smul]; simp
      _ = g.a := by rw [hγ_smul, eval_one_zero]
  rw [hf_eval, hk₀_cast]
  change (kZ ^ 2 * g.a : ℤ) = (m : ℤ)
  exact hm_eq_k2a.symm

/-- When $m \in \mathbb{N}$ is squarefree, the coordinates $(x, y)$ constructively extracted by
`extractReprCoords` are automatically coprime (`IsCoprime x y`). -/
theorem isCoprime_extractReprCoords_of_squarefree (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (f : ↥(posDef n ⊓ primitiveForms (-n)))
    (I : (QuadraticOrder.numberFieldOrder (-n) hn).invertibleProperFractionalIdeals)
    {α β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0}
    (hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ, x • α + y • β = z)
    (hI_le : (I.val : FractionalIdeal (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebra⁰
      (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≤ 1)
    (hpic : (QuadraticOrder.numberFieldOrder (-n) hn).mkPic I =
      posDefProperClassToPic n hn (Quotient.mk _ f))
    {m : ℕ} (hsf : Squarefree m) (hnorm : absNormIntegralIdeal (-n) hn I.val = m) :
    let p := extractReprCoords (f : BinaryQuadraticForm ℤ) α β m
    IsCoprime p.1 p.2 ∧ (f : BinaryQuadraticForm ℤ).eval p.1 p.2 = (m : ℤ) := by
  have heval := eval_extractReprCoords n hn f I hspan hI_le hpic hnorm
  exact ⟨isCoprime_of_eval_eq_of_squarefree hsf heval, heval⟩

end TauCeti.BinaryQuadraticForm
