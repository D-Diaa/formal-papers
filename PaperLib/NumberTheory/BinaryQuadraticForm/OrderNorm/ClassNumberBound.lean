module

public import PaperLib.NumberTheory.BinaryQuadraticForm.OrderNorm.Representation
public import PaperLib.NumberTheory.QuadraticForm.GaussComposition
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ Order Class Number Bounds and Benchmarks

This module establishes the unconditional elementary upper bound
$\#\mathrm{Pic}(\mathcal{O}_{-n}) = \#\mathrm{primitiveReducedForms}(n) \le
\mathrm{orderClassNumberBoundConst}(\varepsilon)\, n^{1/2 + \varepsilon}$ in Lean with standard
axioms (and zero megatheorems), together with concrete non-vacuity benchmarks at discriminants
$-20$ (`orderNorm_witness_twenty`) and $-12$ (`orderNorm_witness_twelve`).

## Main declarations

- `TauCeti.card_reducedForms_le_sum_card_divisors`, `TauCeti.orderClassNumberBoundConst`,
  `TauCeti.orderClassNumberBoundConst_def`, `TauCeti.orderClassNumberBoundConst_pos`,
  `TauCeti.card_reducedForms_le_orderClassNumberBoundConst_mul_rpow`,
  `TauCeti.card_primitiveReducedForms_le_orderClassNumberBoundConst_mul_rpow`,
  `TauCeti.exists_pos_card_primitiveReducedForms_le_rpow`
- `TauCeti.BinaryQuadraticForm.nat_card_pic_le_orderClassNumberBoundConst_mul_rpow`,
  `TauCeti.BinaryQuadraticForm.exists_pos_nat_card_pic_le_rpow`
- `TauCeti.BinaryQuadraticForm.nonPrincipalFormTwenty`,
  `TauCeti.BinaryQuadraticForm.orderNorm_witness_twenty`,
  `TauCeti.BinaryQuadraticForm.orderNorm_witness_twelve`
-/

public section

open Finset FractionalIdeal MulAction QuadraticAlgebra
open scoped BigOperators MatrixGroups NumberField nonZeroDivisors

namespace TauCeti

/-! ### 1. Unconditional Analytic Upper Bound $h(\mathcal{O}_{-n}) =
O_\varepsilon(n^{1/2 + \varepsilon})$ -/

section OrderClassNumberBound

/-- **Divisor-sum bound on reduced binary quadratic forms**: for every natural number $n$
(including $n = 0$), partitioning $\mathrm{reducedForms}(n)$ by the middle coefficient
$b \in [-\lfloor \sqrt{n / 3} \rfloor, \lfloor \sqrt{n / 3} \rfloor]$ and injecting each fiber into
$\mathrm{divisors}(n + b^2)$ via $f \mapsto |a_f|$ yields
$\#\mathrm{reducedForms}(n) \le \sum_{|b| \le \lfloor \sqrt{n / 3} \rfloor} \tau(n + b^2)$. -/
theorem card_reducedForms_le_sum_card_divisors (n : ℕ) :
    #(reducedForms n) ≤
      ∑ b ∈ Finset.Icc (-((n / 3).sqrt : ℤ)) ((n / 3).sqrt : ℤ),
        #((n : ℤ) + b ^ 2).natAbs.divisors := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  let B : ℤ := ((n / 3).sqrt : ℤ)
  have hb_mem : ∀ f ∈ reducedForms n, f.b ∈ Finset.Icc (-B) B := by
    intro f hf
    obtain ⟨hd, hred⟩ := (mem_reducedForms hn0).mp hf
    have ha_pos : 0 < f.a := a_pos_of_mem_reducedForms hf
    obtain ⟨hba, hac, -⟩ := isReducedForm_iff.mp hred
    rw [BinaryQuadraticForm.discrim_def, _root_.discrim] at hd
    have hbb : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha_pos])
    have hac2 : f.a ^ 2 ≤ f.a * f.c := by rw [sq]; exact mul_le_mul_of_nonneg_left hac ha_pos.le
    have h3a2 : 3 * f.a ^ 2 ≤ (n : ℤ) := by linarith
    lift f.a to ℕ using ha_pos.le with aN haN
    have h3aN : 3 * aN ^ 2 ≤ n := by exact_mod_cast h3a2
    have ha_le : aN ≤ (n / 3).sqrt := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    rw [Finset.mem_Icc]
    have habs := abs_le.mp hba
    exact ⟨by dsimp only [B]; omega, by dsimp only [B]; omega⟩
  have hcover : reducedForms n =
      (Finset.Icc (-B) B).biUnion (fun b ↦ {f ∈ reducedForms n | f.b = b}) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hf ↦ ⟨f.b, hb_mem f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ ↦ hf⟩
  calc #(reducedForms n)
      = #((Finset.Icc (-B) B).biUnion (fun b ↦ {f ∈ reducedForms n | f.b = b})) :=
          congrArg Finset.card hcover
    _ ≤ ∑ b ∈ Finset.Icc (-B) B, #{f ∈ reducedForms n | f.b = b} := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ Finset.Icc (-B) B, #((n : ℤ) + b ^ 2).natAbs.divisors := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        refine Finset.card_le_card_of_injOn (fun f ↦ f.a.natAbs) (fun f hf ↦ ?_)
          (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
        · obtain ⟨hfr, rfl⟩ := Finset.mem_filter.mp hf
          obtain ⟨hd, _⟩ := (mem_reducedForms hn0).mp hfr
          rw [BinaryQuadraticForm.discrim_def, _root_.discrim] at hd
          have h4ac : 4 * f.a * f.c = (n : ℤ) + f.b ^ 2 := by linarith
          have hdvdZ : f.a ∣ (n : ℤ) + f.b ^ 2 := ⟨4 * f.c, by linarith⟩
          have hdvdN : f.a.natAbs ∣ ((n : ℤ) + f.b ^ 2).natAbs := Int.natAbs_dvd_natAbs.mpr hdvdZ
          have hposZ : 0 < (n : ℤ) + f.b ^ 2 := by positivity
          exact Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hposZ.ne'⟩
        · obtain ⟨hfr₁, hb₁⟩ := Finset.mem_filter.mp hf₁
          obtain ⟨hfr₂, hb₂⟩ := Finset.mem_filter.mp hf₂
          have ha₁_pos : 0 < f₁.a := a_pos_of_mem_reducedForms hfr₁
          have ha₂_pos : 0 < f₂.a := a_pos_of_mem_reducedForms hfr₂
          have ha_eq : f₁.a = f₂.a := by
            have := congrArg (Int.ofNat : ℕ → ℤ) heq
            simpa only [Int.ofNat_eq_natCast, Int.natCast_natAbs, abs_of_pos ha₁_pos,
              abs_of_pos ha₂_pos] using this
          have hb_eq : f₁.b = f₂.b := hb₁.trans hb₂.symm
          obtain ⟨hd₁, _⟩ := (mem_reducedForms hn0).mp hfr₁
          obtain ⟨hd₂, _⟩ := (mem_reducedForms hn0).mp hfr₂
          have hdisc_eq : f₁.discrim = f₂.discrim := hd₁.trans hd₂.symm
          rw [BinaryQuadraticForm.discrim_def, BinaryQuadraticForm.discrim_def,
            _root_.discrim, _root_.discrim, ha_eq, hb_eq] at hdisc_eq
          have h4a_ne : 4 * f₂.a ≠ 0 := mul_ne_zero (by decide) ha₂_pos.ne'
          have hc_eq : f₁.c = f₂.c := mul_left_cancel₀ h4a_ne (by linarith)
          exact BinaryQuadraticForm.ext ha_eq hb_eq hc_eq

/-- Explicit positive constant $C_\varepsilon = 3 \cdot 2^\varepsilon \cdot
\mathrm{divisorRpowBoundConst}(\varepsilon) > 0$ in the unconditional upper bound
$\#\mathrm{reducedForms}(n) \le C_\varepsilon n^{1/2 + \varepsilon}$. -/
noncomputable def orderClassNumberBoundConst (ε : ℝ) : ℝ :=
  3 * (2 : ℝ) ^ ε * Nat.divisorRpowBoundConst ε

/-- Definitional formula for `orderClassNumberBoundConst`. -/
theorem orderClassNumberBoundConst_def (ε : ℝ) :
    orderClassNumberBoundConst ε = 3 * (2 : ℝ) ^ ε * Nat.divisorRpowBoundConst ε := by
  rw [orderClassNumberBoundConst]

/-- For every $\varepsilon > 0$, `orderClassNumberBoundConst ε` is strictly positive. -/
theorem orderClassNumberBoundConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < orderClassNumberBoundConst ε := by
  rw [orderClassNumberBoundConst_def]
  have hdiv := Nat.divisorRpowBoundConst_pos hε
  positivity

/-- **Explicit unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ bound on `#(reducedForms n)`**:
for every $\varepsilon > 0$ and every $n \in \mathbb{N}$ (including $n = 0$),
$\#\mathrm{reducedForms}(n) \le \mathrm{orderClassNumberBoundConst}(\varepsilon) \cdot
n^{1/2 + \varepsilon}$. -/
theorem card_reducedForms_le_orderClassNumberBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (#(reducedForms n) : ℝ) ≤ orderClassNumberBoundConst ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hpos : (1 : ℝ) / 2 + ε ≠ 0 := by linarith
    rw [reducedForms_zero, Finset.card_empty, Nat.cast_zero, Real.zero_rpow hpos, mul_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  let s : ℕ := (n / 3).sqrt
  have hs_sq : s ^ 2 ≤ n := by rw [sq]; exact (Nat.sqrt_le (n / 3)).trans (Nat.div_le_self n 3)
  have hs_le_sqrt : (s : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hs_sq)
  have hcard_Icc : (#(Finset.Icc (-(s : ℤ)) (s : ℤ)) : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hcardZ : #(Finset.Icc (-(s : ℤ)) (s : ℤ)) = 2 * s + 1 := by
      rw [Int.card_Icc]
      omega
    have h1_le_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hn1 (by norm_num)
    have hcast : (#(Finset.Icc (-(s : ℤ)) (s : ℤ)) : ℝ) = 2 * (s : ℝ) + 1 := by
      exact_mod_cast hcardZ
    linarith
  have hCdiv_pos : 0 < Nat.divisorRpowBoundConst ε := Nat.divisorRpowBoundConst_pos hε
  have hterm : ∀ b ∈ Finset.Icc (-(s : ℤ)) (s : ℤ),
      (#((n : ℤ) + b ^ 2).natAbs.divisors : ℝ) ≤
        Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    have hb_sq : b ^ 2 ≤ (s : ℤ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_le, abs_of_nonneg (by positivity)]; exact ⟨hb1, hb2⟩)
    have hnb_le : ((n : ℤ) + b ^ 2).natAbs ≤ 2 * n := by
      have hsZ : (s : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hs_sq
      have hposZ : 0 ≤ (n : ℤ) + b ^ 2 := by positivity
      omega
    calc (#((n : ℤ) + b ^ 2).natAbs.divisors : ℝ)
        ≤ Nat.divisorRpowBoundConst ε * (((n : ℤ) + b ^ 2).natAbs : ℝ) ^ ε :=
          Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε _
      _ ≤ Nat.divisorRpowBoundConst ε * ((2 * n : ℕ) : ℝ) ^ ε := by
          gcongr
      _ = Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
          ring
  calc (#(reducedForms n) : ℝ)
      ≤ ∑ b ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), (#((n : ℤ) + b ^ 2).natAbs.divisors : ℝ) := by
          exact_mod_cast card_reducedForms_le_sum_card_divisors n
    _ ≤ ∑ _ ∈ Finset.Icc (-(s : ℤ)) (s : ℤ),
          (Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε) :=
          Finset.sum_le_sum hterm
    _ = (#(Finset.Icc (-(s : ℤ)) (s : ℤ)) : ℝ) *
          (Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (n : ℝ) ^ ((1 : ℝ) / 2)) *
          (Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε) := by
          gcongr
    _ = orderClassNumberBoundConst ε * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ε) := by
          rw [orderClassNumberBoundConst_def]; ring
    _ = orderClassNumberBoundConst ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hn_pos)]

/-- **Explicit unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ bound on
`#(primitiveReducedForms n)`**: for every $\varepsilon > 0$ and every $n \in \mathbb{N}$ (including
$n = 0$), `#(primitiveReducedForms n) ≤ orderClassNumberBoundConst ε * n^(1/2 + ε)`. -/
theorem card_primitiveReducedForms_le_orderClassNumberBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) :
    (#(primitiveReducedForms n) : ℝ) ≤
      orderClassNumberBoundConst ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hsub : #(primitiveReducedForms n) ≤ #(reducedForms n) :=
    Finset.card_le_card (primitiveReducedForms_subset_reducedForms n)
  exact (Nat.cast_le.mpr hsub).trans
    (card_reducedForms_le_orderClassNumberBoundConst_mul_rpow hε n)

/-- **Unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ upper bound on primitive reduced form
counts**: for every $\varepsilon > 0$, there exists $C > 0$ such that for every $n \in \mathbb{N}$,
`#(primitiveReducedForms n) ≤ C * n^(1/2 + ε)`. -/
theorem exists_pos_card_primitiveReducedForms_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (#(primitiveReducedForms n) : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  ⟨orderClassNumberBoundConst ε, orderClassNumberBoundConst_pos hε,
    card_primitiveReducedForms_le_orderClassNumberBoundConst_mul_rpow hε⟩

end OrderClassNumberBound

namespace BinaryQuadraticForm

open GlobalNumberFields

/-- **Explicit unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ upper bound on the Picard group
order of an imaginary quadratic order**: for every $\varepsilon > 0$, every $n \ge 1$, and
$-n \equiv 0 \text{ or } 1 \pmod{4}$,
`Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) ≤ orderClassNumberBoundConst ε *
n^(1/2 + ε)`. -/
theorem nat_card_pic_le_orderClassNumberBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    (Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) : ℝ) ≤
      orderClassNumberBoundConst ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rw [nat_card_pic n hn]
  exact card_primitiveReducedForms_le_orderClassNumberBoundConst_mul_rpow hε n

/-- **Unconditional $O_\varepsilon(n^{1/2 + \varepsilon})$ upper bound on imaginary quadratic order
class numbers** (proved under standard Lean axioms, zero megatheorems): for every
$\varepsilon > 0$, there exists $C > 0$ such that for every $n \ge 1$ with
$-n \equiv 0 \text{ or } 1 \pmod{4}$,
`Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) ≤ C * n^(1/2 + ε)`. -/
theorem exists_pos_nat_card_pic_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1),
      (Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) : ℝ) ≤
        C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  ⟨orderClassNumberBoundConst ε, orderClassNumberBoundConst_pos hε,
    fun n _ hn ↦ nat_card_pic_le_orderClassNumberBoundConst_mul_rpow hε n hn⟩

/-! ### 2. Concrete Non-Vacuity Benchmarks at Discriminants $-20$ and $-12$ -/

section Benchmarks

/-- Non-principal primitive positive definite reduced form $f_{20}(x, y) = 2 x^2 + 2 x y + 3 y^2$
of discriminant $-20$. -/
def nonPrincipalFormTwenty : ↥(posDef 20 ⊓ primitiveForms (-20)) :=
  ⟨⟨2, 2, 3⟩, (mem_posDef_inf_primitiveForms 20).mpr
    ⟨by decide, by decide, isPrimitive_of_linearCombination_eq_one _ (-1) 0 1 (by decide)⟩⟩

/-- **Benchmark at $n = 20$ ($\mathrm{Cl}(-20) \cong \mathbb{Z}/2\mathbb{Z}$)**: the form
$f_{20}(x, y) = 2 x^2 + 2 x y + 3 y^2$ has nontrivial Picard class in
$\mathrm{Pic}(\mathcal{O}_{-20})$, does not represent $4$ (whereas the principal form $x^2 + 5 y^2$
does), and `extractReprCoords` constructively recovers integer coordinates $(x, y)$ with
$2 x^2 + 2 x y + 3 y^2 = 2$ (squarefree) and $2 x^2 + 2 x y + 3 y^2 = 8$ (non-squarefree). -/
theorem orderNorm_witness_twenty :
    let hn20 : (-(20 : ℕ) : ℤ) % 4 = 0 ∨ (-(20 : ℕ) : ℤ) % 4 = 1 := Or.inl rfl
    posDefProperClassToPic 20 hn20 (Quotient.mk _ nonPrincipalFormTwenty) ≠ 1 ∧
      (¬ ∃ x y : ℤ, (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ).eval x y = 4) ∧
      (let p2 := extractReprCoords (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ)
        (2 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)
        ((nonPrincipalFormTwenty : BinaryQuadraticForm ℤ).idealGenerator (-20)) 2
       IsCoprime p2.1 p2.2 ∧
         (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ).eval p2.1 p2.2 = 2) ∧
      (let p8 := extractReprCoords (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ)
        (4 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)
        ((2 : ℤ) • (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ).idealGenerator (-20)) 8
       (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ).eval p8.1 p8.2 = 8) := by
  intro hn20
  have : Fact (¬ IsSquare (-(20 : ℕ) : ℤ)) := Int.instFactNotIsSquareNegNatCast 20
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    have h0_eq : (1 : Pic (QuadraticOrder.numberFieldOrder (-20) hn20)) =
        posDefProperClassToPic 20 hn20
          (Quotient.mk _ ⟨principalForm (-20),
            principalForm_mem_posDef_inf_primitiveForms 20 hn20⟩) := by
      rw [posDefProperClassToPic_mk]
      exact (picClass_eq_one_of_isUnit_a (-20) hn20 (by simp)).symm
    have hclass := posDefProperClassToPic_injective 20 hn20 (h1.trans h0_eq)
    obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (Quotient.exact hclass)
    have hred_eq : (γ • (principalForm (-20) : BinaryQuadraticForm ℤ)).gaussReduce =
        (principalForm (-20)).gaussReduce :=
      gaussReduce_smul (by simp) (by rw [discrim_principalForm (D := -20) hn20]; decide) γ
    have hγ_val : γ • (principalForm (-20) : BinaryQuadraticForm ℤ) =
        (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ) := congrArg Subtype.val hγ
    rw [hγ_val] at hred_eq
    have h1_red : IsReducedForm (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ) := by
      rw [isReducedForm_iff]; decide
    have h2_red : IsReducedForm (principalForm (-20)) := by
      rw [isReducedForm_iff]; simp
    rw [gaussReduce_of_isReducedForm h1_red, gaussReduce_of_isReducedForm h2_red] at hred_eq
    have ha := congrArg BinaryQuadraticForm.a hred_eq
    norm_num [nonPrincipalFormTwenty] at ha
  · rintro ⟨x, y, h4⟩
    have hsq := four_mul_a_mul_eval_of_discrim_eq_neg
      (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ) (D := 20) (by decide) x y
    rw [h4] at hsq
    change 4 * 2 * 4 = (2 * 2 * x + 2 * y) ^ 2 + 20 * y ^ 2 at hsq
    have hu : (2 * x + y) ^ 2 + 5 * y ^ 2 = 8 := by linarith
    have hy_sq : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
    have hy_cases : y = -1 ∨ y = 0 ∨ y = 1 := by
      have : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hy_cases with rfl | rfl | rfl
    · have h3 : (2 * x - 1) ^ 2 = 3 := by linarith
      have hle : x = 0 ∨ x = 1 := by
        have : -1 ≤ 2 * x - 1 ∧ 2 * x - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hle with rfl | rfl <;> norm_num at h3
    · have h2 : x ^ 2 = 2 := by linarith
      have hle : x = -1 ∨ x = 0 ∨ x = 1 := by
        have : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hle with rfl | rfl | rfl <;> norm_num at h2
    · have h3 : (2 * x + 1) ^ 2 = 3 := by linarith
      have hle : x = -1 ∨ x = 0 := by
        have : -1 ≤ 2 * x + 1 ∧ 2 * x + 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      rcases hle with rfl | rfl <;> norm_num at h3
  · let f20 := (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ)
    have hfD : f20.discrim = -20 := by decide
    have hfp : f20.IsPrimitive :=
      isPrimitive_of_linearCombination_eq_one _ (-1) 0 1 (by decide)
    let I := f20.invertibleFractionalIdeal (-20) hfD hfp
    have hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ,
        x • (2 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) + y • f20.idealGenerator (-20) = z := by
      intro z
      rw [coe_invertibleFractionalIdeal]
      exact mem_fractionalIdeal_iff f20 (-20) hfD z
    have hle : (I.val : FractionalIdeal
        (QuadraticOrder.numberFieldOrder (-20) hn20).toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)) ≤ 1 := by
      rw [coe_invertibleFractionalIdeal]
      exact fractionalIdeal_le_one f20 (-20) hfD
    have hpic : (QuadraticOrder.numberFieldOrder (-20) hn20).mkPic I =
        posDefProperClassToPic 20 hn20 (Quotient.mk _ nonPrincipalFormTwenty) := by
      rw [posDefProperClassToPic_mk, picClass_def]
      rfl
    have hnorm : QuadraticOrder.absNormIntegralIdeal (-20) hn20 I.val = 2 := by
      rw [coe_invertibleFractionalIdeal, QuadraticOrder.absNormIntegralIdeal_fractionalIdeal]
      rfl
    exact isCoprime_extractReprCoords_of_squarefree 20 hn20 nonPrincipalFormTwenty I hspan hle hpic
      Nat.prime_two.squarefree hnorm
  · let O20 := QuadraticOrder.numberFieldOrder (-20) hn20
    let f20 := (nonPrincipalFormTwenty : BinaryQuadraticForm ℤ)
    have hfD : f20.discrim = -20 := by decide
    have hfp : f20.IsPrimitive :=
      isPrimitive_of_linearCombination_eq_one _ (-1) 0 1 (by decide)
    let u2 : (QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)ˣ := Units.mk0 2 (by norm_num)
    let I : O20.invertibleProperFractionalIdeals :=
      toPrincipalIdeal _ _ u2 * f20.invertibleFractionalIdeal (-20) hfD hfp
    have hI_val : (I.val : FractionalIdeal O20.toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)) =
        spanSingleton O20.toSubalgebra⁰ (2 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) *
          f20.fractionalIdeal (-20) hfD := by
      rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, coe_invertibleFractionalIdeal]
    have hspan : ∀ z, z ∈ I.val ↔ ∃ x y : ℤ,
        x • (4 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) +
          y • ((2 : ℤ) • f20.idealGenerator (-20)) = z := by
      intro z
      rw [hI_val, FractionalIdeal.mem_singleton_mul (R := O20.toSubalgebra)]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, y, rfl⟩ := (mem_fractionalIdeal_iff f20 (-20) hfD w).mp hw
        refine ⟨x, y, ?_⟩
        change x • (4 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) +
          y • ((2 : ℤ) • f20.idealGenerator (-20)) =
          2 * (x • (2 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) + y • f20.idealGenerator (-20))
        simp only [zsmul_eq_mul]
        ring
      · rintro ⟨x, y, rfl⟩
        refine ⟨x • (2 : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) + y • f20.idealGenerator (-20),
          (mem_fractionalIdeal_iff f20 (-20) hfD _).mpr ⟨x, y, rfl⟩, ?_⟩
        simp only [zsmul_eq_mul]
        ring
    have hle : (I.val : FractionalIdeal O20.toSubalgebra⁰
        (QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0)) ≤ 1 := by
      rw [hI_val]
      intro z hz
      obtain ⟨w, hw, rfl⟩ := (FractionalIdeal.mem_singleton_mul (R := O20.toSubalgebra)).mp hz
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff O20.toSubalgebra⁰).mp
        (fractionalIdeal_le_one f20 (-20) hfD hw)
      apply (FractionalIdeal.mem_one_iff O20.toSubalgebra⁰).mpr
      refine ⟨⟨2 * w, ?_⟩, rfl⟩
      exact O20.toSubalgebra.mul_mem (O20.toSubalgebra.natCast_mem 2) (ha ▸ a.2)
    have hpic : O20.mkPic I =
        posDefProperClassToPic 20 hn20 (Quotient.mk _ nonPrincipalFormTwenty) := by
      rw [map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul, posDefProperClassToPic_mk, picClass_def]
      rfl
    have hnorm : QuadraticOrder.absNormIntegralIdeal (-20) hn20 I.val = 8 := by
      rw [hI_val]
      have h1 := QuadraticOrder.absNormIntegralIdeal_spanSingleton_natCast_mul (-20) hn20
        (k := 2) (by decide) (fractionalIdeal_le_one f20 (-20) hfD)
      rw [QuadraticOrder.absNormIntegralIdeal_fractionalIdeal f20 (-20) hfD] at h1
      change QuadraticOrder.absNormIntegralIdeal (-20) hn20
        (spanSingleton O20.toSubalgebra⁰ ((2 : ℕ) : QuadraticAlgebra ℚ ((-20 : ℤ) : ℚ) 0) *
          f20.fractionalIdeal (-20) hfD) = 8
      rw [h1]
      rfl
    exact eval_extractReprCoords 20 hn20 nonPrincipalFormTwenty I hspan hle hpic hnorm

/-- **Benchmark at $n = 12$ (conductor $f = 2$, $\mathcal{O}_{-12} = \mathbb{Z}[\sqrt{-3}]$)**:
the non-maximal order $\mathcal{O}_{-12}$ has discriminant $-12$, class number
$\#\mathrm{Pic}(\mathcal{O}_{-12}) = 1$, and principal form $x^2 + 3 y^2$; the target $m = 4$
admits **both** the primitive representation $1^2 + 3 \cdot 1^2 = 4$ and the imprimitive
representation $2^2 + 3 \cdot 0^2 = 4$. -/
theorem orderNorm_witness_twelve :
    let hn12 : (-(12 : ℕ) : ℤ) % 4 = 0 ∨ (-(12 : ℕ) : ℤ) % 4 = 1 := Or.inl rfl
    (QuadraticOrder.numberFieldOrder (-(12 : ℕ) : ℤ) hn12).discr = -12 ∧
      Nat.card (Pic (QuadraticOrder.numberFieldOrder (-(12 : ℕ) : ℤ) hn12)) = 1 ∧
      IsCoprime (1 : ℤ) 1 ∧ (principalForm (-12)).eval 1 1 = 4 ∧
      ¬ IsCoprime (2 : ℤ) 0 ∧ (principalForm (-12)).eval 2 0 = 4 := by
  intro hn12
  have : Fact (¬ IsSquare (-(12 : ℕ) : ℤ)) := Int.instFactNotIsSquareNegNatCast 12
  refine ⟨QuadraticOrder.numberFieldOrder_discr (-12) hn12, ?_, isCoprime_one_left, ?_, ?_, ?_⟩
  · rw [nat_card_pic 12 hn12]
    decide +kernel
  · rw [eval_def, principalForm_a, principalForm_b, principalForm_c]
    norm_num
  · intro hcop
    have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
    norm_num at hg
  · rw [eval_def, principalForm_a, principalForm_b, principalForm_c]
    norm_num

end Benchmarks

end BinaryQuadraticForm

end TauCeti
