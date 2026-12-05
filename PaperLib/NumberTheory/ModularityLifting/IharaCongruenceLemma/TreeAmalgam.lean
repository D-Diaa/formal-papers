module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Serre–Ihara Amalgamated Free Product Decomposition of $\mathrm{SL}_2(\mathbb{Z}[1/\ell])$

This module proves, under standard Lean axioms, the Serre–Ihara amalgamated free product
decomposition of $\mathrm{SL}_2(\mathbb{Z}[1/\ell])$ over the Iwahori congruence subgroup
$\Gamma_0(\ell)$ for a prime $\ell$, via Whitehead elementary generation and Bruhat–Tits
ultrametric ping-pong on $\mathbb{Z}[1/\ell]^2$, together with concrete witnesses at
$\ell = 2, 3$ and a composite sharpness counterexample at $\ell = 6$.

## Main declarations

- **Degeneracy embeddings and $\mathrm{SL}_2$ amalgam diagram**:
  `GammaUpper0`, `mem_gammaUpper0_iff`, `mem_gammaUpper0_iff_dvd`, `mem_gamma0_iff_dvd`,
  `sl2StdEmb`, `sl2StdEmb_injective`, `sl2ConjEmb`, `sl2ConjEmb_injective`, `gamma0SwapHom`,
  `gamma0SwapHom_injective`, `gamma0SwapHom_range`, `sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom`,
  `sl2StdEmb_range_inf_sl2ConjEmb_range`, `sl2AmalgamDiagram`, `sl2AmalgamDiagram_injective`,
  `amalgamToSl2ZInv`.
- **Surjectivity, Bruhat–Tits pole filtration, and Main Theorem**:
  `zInv_unit_eq_pm_selfZPow`, `amalgamToSl2ZInv_surjective`, `BoundedPole`, `ExactPole`,
  `PingStateF`, `PingStateT`, `sl2ActVec`, `not_boundedPole_zero_of_exactPole_succ`,
  `pingStateT_of_pingStateF_sl2ConjEmb`, `pingStateF_succ_of_pingStateT_sl2StdEmb`,
  `amalgamToSl2ZInv_injective`, `amalgamToSl2ZInv_bijective`, `sl2ZInvEquivAmalgam`.
- **Concrete witnesses and composite primality sharpness**:
  `lowerTwo_mem_gammaUpper0_two`, `upperThree_mem_gammaUpper0_three`,
  `boundedPole_two_invSelf`, `boundedPole_three_invSelf`, `exactPole_two_invSelf`,
  `exactPole_three_invSelf_sq`, `pingStateF_two_witness`, `pingStateF_three_witness`,
  `pingStateT_two_witness`, `pingStateT_three_witness`, `bruhatTitsWord_two_not_mem_stdRange`,
  `bruhatTitsWord_three_not_mem_stdRange`, `sl2ZInv_equiv_amalgam_two`,
  `sl2ZInv_equiv_amalgam_three`, `not_injective_amalgamToSl2ZInv_six`.

## References

- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics, Chapter II, Section 1.4,
  Corollary 1.
- Y. Ihara (1966), *On discrete subgroups of the two by two projective linear group over
  $p$-adic fields*, J. Math. Soc. Japan 18, 219–235.
- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*,
  Invent. Math. 100, 431–476, Section 3.
-/

@[expose] public section

open scoped MatrixGroups

namespace ModularityLifting.IharaCongruence.TreeAmalgam

/-! ### 1. Matrix Scaffolding, Degeneracy Embeddings, and the $\mathrm{SL}_2$ Amalgam Diagram -/

private theorem sl2_ext {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private def mkSL2 {R : Type*} [CommRing R] (a b c d : R) (hdet : a * d - b * c = 1) : SL(2, R) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩

@[simp] private theorem mkSL2_00 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 0 = a := rfl

@[simp] private theorem mkSL2_01 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 1 = b := rfl

@[simp] private theorem mkSL2_10 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 0 = c := rfl

@[simp] private theorem mkSL2_11 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 1 = d := rfl

private theorem sl2_mul_00 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  change (A.1 * B.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_01 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change (A.1 * B.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_10 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  change (A.1 * B.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_11 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  change (A.1 * B.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mkSL2_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ : R) (h₁ : a₁ * d₁ - b₁ * c₁ = 1)
    (a₂ b₂ c₂ d₂ : R) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    mkSL2 a₁ b₁ c₁ d₁ h₁ * mkSL2 a₂ b₂ c₂ d₂ h₂ =
      mkSL2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) (by
        calc
          (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) - (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂)
              = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by ring
          _ = 1 := by rw [h₁, h₂, mul_one]) :=
  sl2_ext (sl2_mul_00 _ _) (sl2_mul_01 _ _) (sl2_mul_10 _ _) (sl2_mul_11 _ _)

private theorem mkSL2_eq_iff {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ : R)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (a₂ b₂ c₂ d₂ : R) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    mkSL2 a₁ b₁ c₁ d₁ h₁ = mkSL2 a₂ b₂ c₂ d₂ h₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h => ⟨congr_arg (· 0 0) h, congr_arg (· 0 1) h,
    congr_arg (· 1 0) h, congr_arg (· 1 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rfl

private theorem sl2_det_expl {R : Type*} [CommRing R] (A : SL(2, R)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2_one_00 {R : Type*} [CommRing R] : (1 : SL(2, R)) 0 0 = 1 := rfl

private theorem sl2_one_01 {R : Type*} [CommRing R] : (1 : SL(2, R)) 0 1 = 0 := rfl

private theorem sl2_one_10 {R : Type*} [CommRing R] : (1 : SL(2, R)) 1 0 = 0 := rfl

private theorem sl2_one_11 {R : Type*} [CommRing R] : (1 : SL(2, R)) 1 1 = 1 := rfl

private theorem sl2_inv_eq_mkSL2 {R : Type*} [CommRing R] (A : SL(2, R)) :
    A⁻¹ = mkSL2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) (by
      calc
        A 1 1 * A 0 0 - -A 0 1 * -A 1 0 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by ring
        _ = 1 := sl2_det_expl A) := by
  apply mul_left_cancel (a := A)
  rw [mul_inv_cancel]
  apply sl2_ext
  · rw [sl2_mul_00, mkSL2_00, mkSL2_10, sl2_one_00]
    calc
      1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := (sl2_det_expl A).symm
      _ = A 0 0 * A 1 1 + A 0 1 * -A 1 0 := by ring
  · rw [sl2_mul_01, mkSL2_01, mkSL2_11, sl2_one_01]
    ring
  · rw [sl2_mul_10, mkSL2_00, mkSL2_10, sl2_one_10]
    ring
  · rw [sl2_mul_11, mkSL2_01, mkSL2_11, sl2_one_11]
    calc
      1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := (sl2_det_expl A).symm
      _ = A 1 0 * -A 0 1 + A 1 1 * A 0 0 := by ring

private theorem mkSL2_inv {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (mkSL2 a b c d h)⁻¹ = mkSL2 d (-b) (-c) a (by
      calc
        d * a - -b * -c = a * d - b * c := by ring
        _ = 1 := h) := by
  rw [sl2_inv_eq_mkSL2]
  rfl

private theorem algebraMap_zInv_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (algebraMap ℤ (Localization.Away (ℓ : ℤ))) :=
  IsLocalization.injective (Localization.Away (ℓ : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr hℓ))

/-- The upper-triangular Iwahori congruence subgroup $\Gamma^0(\ell) \le \mathrm{SL}_2(\mathbb{Z})$
consisting of integer matrices whose $(0, 1)$ entry vanishes modulo $\ell$. -/
def GammaUpper0 (ℓ : ℕ) : Subgroup SL(2, ℤ) where
  carrier := { g | (g 0 1 : ZMod ℓ) = 0 }
  one_mem' := by simp
  mul_mem' {a} {b} ha hb := by
    change ((a * b) 0 1 : ZMod ℓ) = 0
    rw [sl2_mul_01, Int.cast_add, Int.cast_mul, Int.cast_mul, ha, hb]
    ring
  inv_mem' {a} ha := by
    change (a⁻¹ 0 1 : ZMod ℓ) = 0
    rw [sl2_inv_eq_mkSL2, mkSL2_01, Int.cast_neg, ha, neg_zero]

@[simp] theorem mem_gammaUpper0_iff {ℓ : ℕ} {g : SL(2, ℤ)} :
    g ∈ GammaUpper0 ℓ ↔ (g 0 1 : ZMod ℓ) = 0 := Iff.rfl

theorem mem_gammaUpper0_iff_dvd {ℓ : ℕ} {g : SL(2, ℤ)} :
    g ∈ GammaUpper0 ℓ ↔ (ℓ : ℤ) ∣ g 0 1 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) ℓ

theorem mem_gamma0_iff_dvd {ℓ : ℕ} {g : SL(2, ℤ)} :
    g ∈ CongruenceSubgroup.Gamma0 ℓ ↔ (ℓ : ℤ) ∣ g 1 0 :=
  ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) ℓ

/-- The standard degeneracy embedding $\mathrm{SL}_2(\mathbb{Z}) \hookrightarrow
\mathrm{SL}_2(\mathbb{Z}[1/\ell])$ induced by $\mathbb{Z} \to \mathbb{Z}[1/\ell]$. -/
def sl2StdEmb (ℓ : ℕ) : SL(2, ℤ) →* SL(2, Localization.Away (ℓ : ℤ)) :=
  Matrix.SpecialLinearGroup.map (algebraMap ℤ (Localization.Away (ℓ : ℤ)))

@[simp] theorem sl2StdEmb_apply (ℓ : ℕ) (g : SL(2, ℤ)) (i j : Fin 2) :
    sl2StdEmb ℓ g i j = algebraMap ℤ (Localization.Away (ℓ : ℤ)) (g i j) := rfl

theorem sl2StdEmb_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (sl2StdEmb ℓ) := by
  intro g₁ g₂ h
  have hinj := algebraMap_zInv_injective hℓ
  exact sl2_ext (hinj (congr_arg (· 0 0) h)) (hinj (congr_arg (· 0 1) h))
    (hinj (congr_arg (· 1 0) h)) (hinj (congr_arg (· 1 1) h))

private noncomputable def sl2ConjFun (ℓ : ℕ) (g : SL(2, ℤ)) :
    SL(2, Localization.Away (ℓ : ℤ)) :=
  let ι := algebraMap ℤ (Localization.Away (ℓ : ℤ))
  let u := IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)
  mkSL2 (ι (g 0 0)) (ι (g 0 1) * u) (ι (ℓ : ℤ) * ι (g 1 0)) (ι (g 1 1)) (by
    have hmul : ι (ℓ : ℤ) * u = 1 := IsLocalization.Away.mul_invSelf (ℓ : ℤ)
    have hdet : ι (g 0 0) * ι (g 1 1) - ι (g 0 1) * ι (g 1 0) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, sl2_det_expl g, map_one]
    calc
      ι (g 0 0) * ι (g 1 1) - (ι (g 0 1) * u) * (ι (ℓ : ℤ) * ι (g 1 0))
          = ι (g 0 0) * ι (g 1 1) - ι (g 0 1) * ι (g 1 0) * (ι (ℓ : ℤ) * u) := by ring
      _ = 1 := by rw [hmul, mul_one, hdet])

/-- The $\alpha_\ell$-conjugate degeneracy embedding
$\mathrm{SL}_2(\mathbb{Z}) \hookrightarrow \mathrm{SL}_2(\mathbb{Z}[1/\ell])$ sending
$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto
\begin{pmatrix} a & \ell^{-1} b \\ \ell c & d \end{pmatrix}$. -/
noncomputable def sl2ConjEmb (ℓ : ℕ) : SL(2, ℤ) →* SL(2, Localization.Away (ℓ : ℤ)) where
  toFun g :=
    let ι := algebraMap ℤ (Localization.Away (ℓ : ℤ))
    let u := IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)
    ⟨Matrix.of ![![ι (g 0 0), ι (g 0 1) * u], ![ι (ℓ : ℤ) * ι (g 1 0), ι (g 1 1)]], by
      rw [Matrix.det_fin_two_of]
      have hmul : ι (ℓ : ℤ) * u = 1 := IsLocalization.Away.mul_invSelf (ℓ : ℤ)
      have hdet : ι (g 0 0) * ι (g 1 1) - ι (g 0 1) * ι (g 1 0) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, sl2_det_expl g, map_one]
      calc
        ι (g 0 0) * ι (g 1 1) - (ι (g 0 1) * u) * (ι (ℓ : ℤ) * ι (g 1 0))
            = ι (g 0 0) * ι (g 1 1) - ι (g 0 1) * ι (g 1 0) * (ι (ℓ : ℤ) * u) := by ring
        _ = 1 := by rw [hmul, mul_one, hdet]⟩
  map_one' := by
    change sl2ConjFun ℓ 1 = 1
    exact sl2_ext (by simp [sl2ConjFun, sl2_one_00]) (by simp [sl2ConjFun, sl2_one_01])
      (by simp [sl2ConjFun, sl2_one_10]) (by simp [sl2ConjFun, sl2_one_11])
  map_mul' x y := by
    change sl2ConjFun ℓ (x * y) = sl2ConjFun ℓ x * sl2ConjFun ℓ y
    have hmul :
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
          IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (ℓ : ℤ)
    dsimp only [sl2ConjFun]
    rw [mkSL2_mul, mkSL2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sl2_mul_00, map_add, map_mul, map_mul]
      linear_combination -algebraMap ℤ _ (x 0 1) * algebraMap ℤ _ (y 1 0) * hmul
    · rw [sl2_mul_01, map_add, map_mul, map_mul]
      ring
    · rw [sl2_mul_10, map_add, map_mul, map_mul]
      ring
    · rw [sl2_mul_11, map_add, map_mul, map_mul]
      linear_combination -algebraMap ℤ _ (x 1 0) * algebraMap ℤ _ (y 0 1) * hmul

@[simp] theorem sl2ConjEmb_apply_00 (ℓ : ℕ) (g : SL(2, ℤ)) :
    sl2ConjEmb ℓ g 0 0 = algebraMap ℤ (Localization.Away (ℓ : ℤ)) (g 0 0) := rfl

@[simp] theorem sl2ConjEmb_apply_01 (ℓ : ℕ) (g : SL(2, ℤ)) :
    sl2ConjEmb ℓ g 0 1 =
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) (g 0 1) *
        IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) := rfl

@[simp] theorem sl2ConjEmb_apply_10 (ℓ : ℕ) (g : SL(2, ℤ)) :
    sl2ConjEmb ℓ g 1 0 =
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) (g 1 0) := rfl

@[simp] theorem sl2ConjEmb_apply_11 (ℓ : ℕ) (g : SL(2, ℤ)) :
    sl2ConjEmb ℓ g 1 1 = algebraMap ℤ (Localization.Away (ℓ : ℤ)) (g 1 1) := rfl

theorem sl2ConjEmb_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (sl2ConjEmb ℓ) := by
  intro g₁ g₂ h
  have hinj := algebraMap_zInv_injective hℓ
  have hℓz : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hmul :
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
        IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
    IsLocalization.Away.mul_invSelf (ℓ : ℤ)
  apply sl2_ext
  · exact hinj (congr_arg (· 0 0) h)
  · apply hinj
    have h01 := congr_arg (fun M : SL(2, _) =>
      M 0 1 * algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) h
    simp only [sl2ConjEmb_apply_01] at h01
    linear_combination h01 - algebraMap ℤ _ (g₁ 0 1) * hmul + algebraMap ℤ _ (g₂ 0 1) * hmul
  · apply mul_left_cancel₀ hℓz
    apply hinj
    have h10 := congr_arg (· 1 0) h
    simp only [sl2ConjEmb_apply_10, ← map_mul] at h10
    exact h10
  · exact hinj (congr_arg (· 1 1) h)

private def gamma0SwapFun (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) : SL(2, ℤ) :=
  mkSL2 (h.1 0 0) ((ℓ : ℤ) * h.1 0 1) (h.1 1 0 / (ℓ : ℤ)) (h.1 1 1) (by
    have hmul : (ℓ : ℤ) * (h.1 1 0 / (ℓ : ℤ)) = h.1 1 0 :=
      Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h.2)
    calc
      h.1 0 0 * h.1 1 1 - ((ℓ : ℤ) * h.1 0 1) * (h.1 1 0 / (ℓ : ℤ))
          = h.1 0 0 * h.1 1 1 - h.1 0 1 * ((ℓ : ℤ) * (h.1 1 0 / (ℓ : ℤ))) := by ring
      _ = 1 := by rw [hmul, sl2_det_expl h.1])

/-- The level-swap conjugation homomorphism $\Gamma_0(\ell) \to \mathrm{SL}_2(\mathbb{Z})$ sending
$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(\ell)$ to
$\begin{pmatrix} a & \ell b \\ c / \ell & d \end{pmatrix} \in \Gamma^0(\ell)$. -/
def gamma0SwapHom (ℓ : ℕ) : CongruenceSubgroup.Gamma0 ℓ →* SL(2, ℤ) where
  toFun h :=
    ⟨Matrix.of ![![h.1 0 0, (ℓ : ℤ) * h.1 0 1], ![h.1 1 0 / (ℓ : ℤ), h.1 1 1]], by
      rw [Matrix.det_fin_two_of]
      have hmul : (ℓ : ℤ) * (h.1 1 0 / (ℓ : ℤ)) = h.1 1 0 :=
        Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h.2)
      calc
        h.1 0 0 * h.1 1 1 - ((ℓ : ℤ) * h.1 0 1) * (h.1 1 0 / (ℓ : ℤ))
            = h.1 0 0 * h.1 1 1 - h.1 0 1 * ((ℓ : ℤ) * (h.1 1 0 / (ℓ : ℤ))) := by ring
        _ = 1 := by rw [hmul, sl2_det_expl h.1]⟩
  map_one' := by
    change gamma0SwapFun ℓ 1 = 1
    exact sl2_ext (by simp [gamma0SwapFun, sl2_one_00]) (by simp [gamma0SwapFun, sl2_one_01])
      (by simp [gamma0SwapFun, sl2_one_10]) (by simp [gamma0SwapFun, sl2_one_11])
  map_mul' x y := by
    change gamma0SwapFun ℓ (x * y) = gamma0SwapFun ℓ x * gamma0SwapFun ℓ y
    have hx : (ℓ : ℤ) * (x.1 1 0 / (ℓ : ℤ)) = x.1 1 0 :=
      Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp x.2)
    have hy : (ℓ : ℤ) * (y.1 1 0 / (ℓ : ℤ)) = y.1 1 0 :=
      Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp y.2)
    dsimp only [gamma0SwapFun]
    rw [mkSL2_mul, mkSL2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Subgroup.coe_mul, sl2_mul_00]
      linear_combination -x.1 0 1 * hy
    · rw [Subgroup.coe_mul, sl2_mul_01]
      ring
    · rw [Subgroup.coe_mul, sl2_mul_10]
      by_cases hℓ : (ℓ : ℤ) = 0
      · rw [hℓ] at hx hy ⊢
        simp only [zero_mul] at hx hy
        rw [← hx, ← hy]
        simp
      · have hnum :
            x.1 1 0 * y.1 0 0 + x.1 1 1 * y.1 1 0 =
              (ℓ : ℤ) * (x.1 1 0 / (ℓ : ℤ) * y.1 0 0 + x.1 1 1 * (y.1 1 0 / (ℓ : ℤ))) := by
          linear_combination -y.1 0 0 * hx - x.1 1 1 * hy
        rw [hnum, Int.mul_ediv_cancel_left _ hℓ]
    · rw [Subgroup.coe_mul, sl2_mul_11]
      linear_combination -y.1 0 1 * hx

@[simp] theorem gamma0SwapHom_apply_00 (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    gamma0SwapHom ℓ h 0 0 = h.1 0 0 := rfl

@[simp] theorem gamma0SwapHom_apply_01 (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    gamma0SwapHom ℓ h 0 1 = (ℓ : ℤ) * h.1 0 1 := rfl

@[simp] theorem gamma0SwapHom_apply_10 (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    gamma0SwapHom ℓ h 1 0 = h.1 1 0 / (ℓ : ℤ) := rfl

@[simp] theorem gamma0SwapHom_apply_11 (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    gamma0SwapHom ℓ h 1 1 = h.1 1 1 := rfl

theorem gamma0SwapHom_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Function.Injective (gamma0SwapHom ℓ) := by
  intro h₁ h₂ heq
  have hℓz : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  apply Subtype.ext
  apply sl2_ext
  · simpa using congr_arg (· 0 0) heq
  · exact mul_left_cancel₀ hℓz (by simpa using congr_arg (· 0 1) heq)
  · have h10 := congr_arg (fun M : SL(2, ℤ) => (ℓ : ℤ) * M 1 0) heq
    simp only [gamma0SwapHom_apply_10] at h10
    rw [Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h₁.2)] at h10
    rw [Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h₂.2)] at h10
    exact h10
  · simpa using congr_arg (· 1 1) heq

theorem gamma0SwapHom_range {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (gamma0SwapHom ℓ).range = GammaUpper0 ℓ := by
  have hℓz : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    rw [mem_gammaUpper0_iff_dvd, gamma0SwapHom_apply_01]
    exact dvd_mul_right (ℓ : ℤ) (h.1 0 1)
  · intro g hg
    have hb : (ℓ : ℤ) * (g 0 1 / (ℓ : ℤ)) = g 0 1 :=
      Int.mul_ediv_cancel' ((mem_gammaUpper0_iff_dvd).mp hg)
    let h₀ : SL(2, ℤ) :=
      mkSL2 (g 0 0) (g 0 1 / (ℓ : ℤ)) ((ℓ : ℤ) * g 1 0) (g 1 1) (by
        calc
          g 0 0 * g 1 1 - g 0 1 / (ℓ : ℤ) * ((ℓ : ℤ) * g 1 0)
              = g 0 0 * g 1 1 - ((ℓ : ℤ) * (g 0 1 / (ℓ : ℤ))) * g 1 0 := by ring
          _ = 1 := by rw [hb, sl2_det_expl g])
    have hh₀ : h₀ ∈ CongruenceSubgroup.Gamma0 ℓ :=
      (mem_gamma0_iff_dvd).mpr (dvd_mul_right (ℓ : ℤ) (g 1 0))
    refine ⟨⟨h₀, hh₀⟩, sl2_ext rfl hb ?_ rfl⟩
    simp only [gamma0SwapHom_apply_10, h₀, mkSL2_10]
    exact Int.mul_ediv_cancel_left (g 1 0) hℓz

theorem sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    sl2StdEmb ℓ h.1 = sl2ConjEmb ℓ (gamma0SwapHom ℓ h) := by
  have hmul :
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
        IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
    IsLocalization.Away.mul_invSelf (ℓ : ℤ)
  have hc : (ℓ : ℤ) * (h.1 1 0 / (ℓ : ℤ)) = h.1 1 0 :=
    Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h.2)
  apply sl2_ext
  · rfl
  · simp only [sl2StdEmb_apply, sl2ConjEmb_apply_01, gamma0SwapHom_apply_01, map_mul]
    linear_combination -algebraMap ℤ _ (h.1 0 1) * hmul
  · simp only [sl2StdEmb_apply, sl2ConjEmb_apply_10, gamma0SwapHom_apply_10, ← map_mul, hc]
  · rfl

theorem sl2StdEmb_range_inf_sl2ConjEmb_range {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (sl2StdEmb ℓ).range ⊓ (sl2ConjEmb ℓ).range =
      ((sl2StdEmb ℓ).comp (CongruenceSubgroup.Gamma0 ℓ).subtype).range := by
  apply le_antisymm
  · rintro x ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
    have hinj := algebraMap_zInv_injective hℓ
    have h10 := congr_arg (· 1 0) hg₂
    simp only [sl2ConjEmb_apply_10, sl2StdEmb_apply, ← map_mul] at h10
    have hg₁ : g₁ ∈ CongruenceSubgroup.Gamma0 ℓ := by
      rw [mem_gamma0_iff_dvd, (hinj h10).symm]
      exact dvd_mul_right (ℓ : ℤ) (g₂ 1 0)
    exact ⟨⟨g₁, hg₁⟩, rfl⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨⟨h.1, rfl⟩, ⟨gamma0SwapHom ℓ h, (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ h).symm⟩⟩

/-- The $\mathrm{SL}_2$ amalgam diagram indexed by `Bool`, sending `false` to the canonical
inclusion $\Gamma_0(\ell) \hookrightarrow \mathrm{SL}_2(\mathbb{Z})$ and `true` to the level-swap
homomorphism `gamma0SwapHom ℓ`. -/
def sl2AmalgamDiagram (ℓ : ℕ) : Bool → (CongruenceSubgroup.Gamma0 ℓ →* SL(2, ℤ))
  | false => (CongruenceSubgroup.Gamma0 ℓ).subtype
  | true => gamma0SwapHom ℓ

@[simp] theorem sl2AmalgamDiagram_false (ℓ : ℕ) :
    sl2AmalgamDiagram ℓ false = (CongruenceSubgroup.Gamma0 ℓ).subtype := rfl

@[simp] theorem sl2AmalgamDiagram_true (ℓ : ℕ) :
    sl2AmalgamDiagram ℓ true = gamma0SwapHom ℓ := rfl

theorem sl2AmalgamDiagram_injective {ℓ : ℕ} (hℓ : ℓ ≠ 0) (b : Bool) :
    Function.Injective (sl2AmalgamDiagram ℓ b) := by
  cases b
  · exact Subtype.val_injective
  · exact gamma0SwapHom_injective hℓ

/-- The universal homomorphism from the amalgamated free product
$\mathrm{SL}_2(\mathbb{Z}) *_{\Gamma_0(\ell)} \mathrm{SL}_2(\mathbb{Z})$ to
$\mathrm{SL}_2(\mathbb{Z}[1/\ell])$. -/
noncomputable def amalgamToSl2ZInv (ℓ : ℕ) :
    Monoid.PushoutI (sl2AmalgamDiagram ℓ) →* SL(2, Localization.Away (ℓ : ℤ)) :=
  Monoid.PushoutI.lift
    (fun b => match b with
      | false => sl2StdEmb ℓ
      | true => sl2ConjEmb ℓ)
    ((sl2StdEmb ℓ).comp (CongruenceSubgroup.Gamma0 ℓ).subtype)
    (fun b => by
      cases b
      · rfl
      · ext h : 1
        exact (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ h).symm)

@[simp] theorem amalgamToSl2ZInv_of_false (ℓ : ℕ) (g : SL(2, ℤ)) :
    amalgamToSl2ZInv ℓ (Monoid.PushoutI.of false g) = sl2StdEmb ℓ g := by
  simp [amalgamToSl2ZInv]

@[simp] theorem amalgamToSl2ZInv_of_true (ℓ : ℕ) (g : SL(2, ℤ)) :
    amalgamToSl2ZInv ℓ (Monoid.PushoutI.of true g) = sl2ConjEmb ℓ g := by
  simp [amalgamToSl2ZInv]

@[simp] theorem amalgamToSl2ZInv_base (ℓ : ℕ) (h : CongruenceSubgroup.Gamma0 ℓ) :
    amalgamToSl2ZInv ℓ (Monoid.PushoutI.base (sl2AmalgamDiagram ℓ) h) = sl2StdEmb ℓ h.1 := by
  simp [amalgamToSl2ZInv]

/-! ### 2. Units of $\mathbb{Z}[1/\ell]$, Elementary Generation, and Surjectivity -/

/-- Every unit of $\mathbb{Z}[1/\ell]$ for a prime $\ell$ has the form $\pm \ell^r$ for some
$r \in \mathbb{Z}$. -/
theorem zInv_unit_eq_pm_selfZPow {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {x : Localization.Away (ℓ : ℤ)} (hx : IsUnit x) :
    ∃ r : ℤ,
      x = selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r ∨
      x = -selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r := by
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hnt : Nontrivial (Localization.Away (ℓ : ℤ)) :=
    (algebraMap_zInv_injective hℓ.ne_zero).nontrivial
  obtain ⟨a, r, hndvd, hfrac⟩ :=
    exists_reduced_fraction' (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) hx.ne_zero hpz.irreducible
  have hunit_pow : IsUnit (selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r)) :=
    isUnit_iff_exists_inv.mpr ⟨selfZPow (ℓ : ℤ) _ r, selfZPow_neg_mul _ _ r⟩
  have hunit_a : IsUnit (algebraMap ℤ (Localization.Away (ℓ : ℤ)) a) := by
    have heq :
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) a =
          selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r) * x := by
      rw [← hfrac, ← mul_assoc, selfZPow_neg_mul, one_mul]
    exact heq ▸ hunit_pow.mul hx
  obtain ⟨k, hdvdk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (ℓ : ℤ)).mp hunit_a
  have hua : IsUnit a := by
    by_contra hnu
    obtain ⟨p, hp_prime, hpa⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr hnu)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hp_dvd_a : (p : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hpa
    have hp_ell : (p : ℤ) ∣ (ℓ : ℤ) := hp_int.dvd_of_dvd_pow (dvd_trans hp_dvd_a hdvdk)
    rcases hpz.irreducible.dvd_iff.mp hp_ell with hpu | hp_assoc
    · exact hp_int.not_isUnit hpu
    · exact hndvd (dvd_trans hp_assoc.dvd hp_dvd_a)
  refine ⟨r, ?_⟩
  rcases Int.isUnit_iff.mp hua with rfl | rfl
  · left
    rw [← hfrac, RingHom.map_one, mul_one]
  · right
    rw [← hfrac, RingHom.map_neg, RingHom.map_one]
    ring

private def upperElem {R : Type*} [CommRing R] (x : R) : SL(2, R) := mkSL2 1 x 0 1 (by ring)

private def lowerElem {R : Type*} [CommRing R] (x : R) : SL(2, R) := mkSL2 1 0 x 1 (by ring)

private def rotElem (R : Type*) [CommRing R] : SL(2, R) := mkSL2 0 (-1) 1 0 (by ring)

private def negOneElem (R : Type*) [CommRing R] : SL(2, R) := mkSL2 (-1) 0 0 (-1) (by ring)

private noncomputable def diagZPow (ℓ : ℕ) (r : ℤ) : SL(2, Localization.Away (ℓ : ℤ)) :=
  mkSL2
    (selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r) 0 0
    (selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r))
    (by
      rw [mul_zero, sub_zero]
      exact selfZPow_mul_neg (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r)

private theorem diagZPow_zero (ℓ : ℕ) : diagZPow ℓ 0 = 1 :=
  sl2_ext (by simp [diagZPow, sl2_one_00]) (by simp [diagZPow, sl2_one_01])
    (by simp [diagZPow, sl2_one_10]) (by simp [diagZPow, sl2_one_11])

private theorem diagZPow_add (ℓ : ℕ) (r s : ℤ) :
    diagZPow ℓ (r + s) = diagZPow ℓ r * diagZPow ℓ s := by
  dsimp only [diagZPow]
  rw [mkSL2_mul, mkSL2_eq_iff]
  refine ⟨?_, by ring, by ring, ?_⟩
  · rw [selfZPow_add]
    ring
  · rw [neg_add_rev, selfZPow_add]
    ring

private theorem diagZPow_inv (ℓ : ℕ) (r : ℤ) : (diagZPow ℓ r)⁻¹ = diagZPow ℓ (-r) := by
  apply mul_left_cancel (a := diagZPow ℓ r)
  rw [mul_inv_cancel, ← diagZPow_add, add_neg_cancel, diagZPow_zero]

private theorem sl2StdEmb_mkSL2 (ℓ : ℕ) (a b c d : ℤ) (h : a * d - b * c = 1) :
    sl2StdEmb ℓ (mkSL2 a b c d h) =
      mkSL2 (algebraMap ℤ _ a) (algebraMap ℤ _ b) (algebraMap ℤ _ c) (algebraMap ℤ _ d) (by
        rw [← map_mul, ← map_mul, ← map_sub, h, map_one]) :=
  sl2_ext rfl rfl rfl rfl

private theorem diagZPow_mem_range_amalgam (ℓ : ℕ) (r : ℤ) :
    diagZPow ℓ r ∈ (amalgamToSl2ZInv ℓ).range := by
  let H := (amalgamToSl2ZInv ℓ).range
  have hStd : ∀ g : SL(2, ℤ), sl2StdEmb ℓ g ∈ H := fun g =>
    ⟨Monoid.PushoutI.of false g, amalgamToSl2ZInv_of_false ℓ g⟩
  have hConj : ∀ g : SL(2, ℤ), sl2ConjEmb ℓ g ∈ H := fun g =>
    ⟨Monoid.PushoutI.of true g, amalgamToSl2ZInv_of_true ℓ g⟩
  have hS : rotElem (Localization.Away (ℓ : ℤ)) ∈ H := by
    have heq : rotElem (Localization.Away (ℓ : ℤ)) = sl2StdEmb ℓ (rotElem ℤ) := by
      dsimp only [rotElem]
      rw [sl2StdEmb_mkSL2, mkSL2_eq_iff]
      simp
    exact heq ▸ hStd (rotElem ℤ)
  have hT_ell : upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) ∈ H := by
    have heq :
        upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) =
          sl2StdEmb ℓ (upperElem (ℓ : ℤ)) := by
      dsimp only [upperElem]
      rw [sl2StdEmb_mkSL2, mkSL2_eq_iff]
      simp
    exact heq ▸ hStd (upperElem (ℓ : ℤ))
  have hT_inv :
      upperElem (IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) ∈ H := by
    have heq :
        upperElem (IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) =
          sl2ConjEmb ℓ (upperElem 1) :=
      sl2_ext (by simp [upperElem]) (by simp [upperElem])
        (by simp [upperElem]) (by simp [upperElem])
    exact heq ▸ hConj (upperElem 1)
  have hL_inv :
      lowerElem (-IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) ∈ H := by
    have heq :
        lowerElem (-IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) =
          rotElem (Localization.Away (ℓ : ℤ)) *
            upperElem (IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) *
            (rotElem (Localization.Away (ℓ : ℤ)))⁻¹ := by
      dsimp only [lowerElem, rotElem, upperElem]
      rw [mkSL2_inv, mkSL2_mul, mkSL2_mul, mkSL2_eq_iff]
      exact ⟨by ring, by ring, by ring, by ring⟩
    exact heq ▸ H.mul_mem (H.mul_mem hS hT_inv) (H.inv_mem hS)
  have hD1 : diagZPow ℓ 1 ∈ H := by
    have hmul :
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
          IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (ℓ : ℤ)
    have hpow1 :
        selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) 1 =
          algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) := by
      simpa using selfZPow_natCast (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) 1
    have hpow_neg1 :
        selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-1) =
          IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) := by
      have h1 := selfZPow_mul_neg (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) 1
      rw [hpow1] at h1
      linear_combination
        -selfZPow (ℓ : ℤ) _ (-1) * hmul + IsLocalization.Away.invSelf (ℓ : ℤ) * h1
    have heq :
        diagZPow ℓ 1 =
          upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) *
            lowerElem (-IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) *
            upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) *
            rotElem (Localization.Away (ℓ : ℤ)) := by
      dsimp only [diagZPow, upperElem, lowerElem, rotElem]
      rw [mkSL2_mul, mkSL2_mul, mkSL2_mul, mkSL2_eq_iff, hpow1, hpow_neg1]
      exact ⟨by linear_combination algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) * hmul,
        by linear_combination -hmul, by linear_combination hmul, by ring⟩
    exact heq ▸ H.mul_mem (H.mul_mem (H.mul_mem hT_ell hL_inv) hT_ell) hS
  have hzpow : ∀ n : ℤ, diagZPow ℓ n = (diagZPow ℓ 1) ^ n := by
    intro n
    induction n with
    | zero => exact diagZPow_zero ℓ
    | succ k ih => rw [diagZPow_add, ih, zpow_add, zpow_one]
    | pred k ih =>
      have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := rfl
      rw [hsub, diagZPow_add, ih, zpow_add, zpow_neg_one, ← diagZPow_inv]
  exact hzpow r ▸ H.zpow_mem hD1 r

private theorem upperElem_mem_range_amalgam (ℓ : ℕ) (x : Localization.Away (ℓ : ℤ)) :
    upperElem x ∈ (amalgamToSl2ZInv ℓ).range := by
  let H := (amalgamToSl2ZInv ℓ).range
  obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (ℓ : ℤ) x
  let m : ℤ := a * (ℓ : ℤ) ^ k
  have hm : upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) m) ∈ H := by
    refine ⟨Monoid.PushoutI.of false (upperElem m), ?_⟩
    rw [amalgamToSl2ZInv_of_false]
    dsimp only [upperElem]
    rw [sl2StdEmb_mkSL2, mkSL2_eq_iff]
    simp
  have hpowk := selfZPow_natCast (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) k
  have hcancel := selfZPow_neg_mul (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (k : ℤ)
  have hm_eq :
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) m =
        x * selfZPow (ℓ : ℤ) _ (k : ℤ) * selfZPow (ℓ : ℤ) _ (k : ℤ) := by
    simp only [m, map_mul, map_pow, ← hk, hpowk]
  have hconj :
      upperElem x =
        diagZPow ℓ (-(k : ℤ)) *
          upperElem (algebraMap ℤ (Localization.Away (ℓ : ℤ)) m) *
          diagZPow ℓ (k : ℤ) := by
    dsimp only [upperElem, diagZPow]
    rw [mkSL2_mul, mkSL2_mul, mkSL2_eq_iff]
    refine ⟨by linear_combination -hcancel, ?_, by ring, ?_⟩
    · rw [hm_eq]
      calc
        x = x * (selfZPow (ℓ : ℤ) _ (-(k : ℤ)) * selfZPow (ℓ : ℤ) _ (k : ℤ)) *
              (selfZPow (ℓ : ℤ) _ (-(k : ℤ)) * selfZPow (ℓ : ℤ) _ (k : ℤ)) := by
              rw [hcancel, mul_one, mul_one]
        _ = _ := by ring
    · rw [neg_neg]
      linear_combination -hcancel
  exact hconj ▸ H.mul_mem (H.mul_mem (diagZPow_mem_range_amalgam ℓ (-(k : ℤ))) hm)
    (diagZPow_mem_range_amalgam ℓ (k : ℤ))

/-- The universal homomorphism `amalgamToSl2ZInv ℓ` is surjective for every prime $\ell$. -/
theorem amalgamToSl2ZInv_surjective {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    Function.Surjective (amalgamToSl2ZInv ℓ) := by
  let H := (amalgamToSl2ZInv ℓ).range
  intro g
  change g ∈ H
  have hStd : ∀ γ : SL(2, ℤ), sl2StdEmb ℓ γ ∈ H := fun γ =>
    ⟨Monoid.PushoutI.of false γ, amalgamToSl2ZInv_of_false ℓ γ⟩
  obtain ⟨k₁, a₁, ha₁⟩ := IsLocalization.Away.surj (ℓ : ℤ) (g 0 0)
  obtain ⟨k₂, c₂, hc₂⟩ := IsLocalization.Away.surj (ℓ : ℤ) (g 1 0)
  let g₁ := g * diagZPow ℓ ((k₁ + k₂ : ℕ) : ℤ)
  let a : ℤ := a₁ * (ℓ : ℤ) ^ k₂
  let c : ℤ := c₂ * (ℓ : ℤ) ^ k₁
  have hg₁_00 : g₁ 0 0 = algebraMap ℤ (Localization.Away (ℓ : ℤ)) a := by
    simp only [g₁, sl2_mul_00, diagZPow, mkSL2_00, mkSL2_10, mul_zero, add_zero,
      selfZPow_natCast, pow_add, ← mul_assoc, ha₁]
    simp [a, map_mul, map_pow]
  have hg₁_10 : g₁ 1 0 = algebraMap ℤ (Localization.Away (ℓ : ℤ)) c := by
    simp only [g₁, sl2_mul_10, diagZPow, mkSL2_00, mkSL2_10, mul_zero, add_zero,
      selfZPow_natCast, pow_add]
    calc
      g 1 0 * (algebraMap ℤ _ (ℓ : ℤ) ^ k₁ * algebraMap ℤ _ (ℓ : ℤ) ^ k₂)
          = (g 1 0 * algebraMap ℤ _ (ℓ : ℤ) ^ k₂) * algebraMap ℤ _ (ℓ : ℤ) ^ k₁ := by ring
      _ = algebraMap ℤ (Localization.Away (ℓ : ℤ)) c := by
          rw [hc₂]
          simp [c, map_mul, map_pow]
  have hac_ne : Int.gcd a c ≠ 0 := by
    intro hgcd
    obtain ⟨ha0, hc0⟩ := Int.gcd_eq_zero_iff.mp hgcd
    have hdet := sl2_det_expl g₁
    rw [hg₁_00, hg₁_10, ha0, hc0, map_zero, zero_mul, mul_zero, sub_zero,
      ← map_zero (algebraMap ℤ _), ← map_one (algebraMap ℤ _)] at hdet
    exact zero_ne_one (algebraMap_zInv_injective hℓ.ne_zero hdet)
  let d : ℤ := (Int.gcd a c : ℤ)
  have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr hac_ne
  have hda : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a c)
  have hdc : d * (c / d) = c := Int.mul_ediv_cancel' (Int.gcd_dvd_right a c)
  let γ : SL(2, ℤ) :=
    mkSL2 (Int.gcdA a c) (Int.gcdB a c) (-(c / d)) (a / d) (by
      apply mul_left_cancel₀ hd_ne
      have hbez := Int.gcd_eq_gcd_ab a c
      change d = a * Int.gcdA a c + c * Int.gcdB a c at hbez
      linear_combination -hbez + Int.gcdA a c * hda + Int.gcdB a c * hdc)
  let g₂ := sl2StdEmb ℓ γ * g₁
  have hg₂_10 : g₂ 1 0 = 0 := by
    simp only [g₂, sl2_mul_10, sl2StdEmb_apply, γ, mkSL2_10, mkSL2_11, hg₁_00, hg₁_10,
      ← map_mul, ← map_add]
    have hzero : -(c / d) * a + a / d * c = 0 := by
      linear_combination (c / d) * hda - (a / d) * hdc
    rw [hzero, map_zero]
  have hdet₂ : g₂ 0 0 * g₂ 1 1 = 1 := by
    have hd2 := sl2_det_expl g₂
    rw [hg₂_10, mul_zero, sub_zero] at hd2
    exact hd2
  have hg₂_mem : g₂ ∈ H := by
    obtain ⟨r, hr | hr⟩ := zInv_unit_eq_pm_selfZPow hℓ (isUnit_iff_exists_inv.mpr ⟨g₂ 1 1, hdet₂⟩)
    · have hcancel := selfZPow_mul_neg (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r
      have hw : g₂ 1 1 = selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r) :=
        left_inv_eq_right_inv (mul_comm (g₂ 1 1) (g₂ 0 0) ▸ hdet₂) (hr ▸ hcancel)
      have heq : g₂ = diagZPow ℓ r * upperElem (selfZPow (ℓ : ℤ) _ (-r) * g₂ 0 1) := by
        dsimp only [diagZPow, upperElem]
        rw [mkSL2_mul]
        apply sl2_ext
        · simp [hr]
        · simp only [mkSL2_01]
          linear_combination -g₂ 0 1 * hcancel
        · simp [hg₂_10]
        · simp [hw]
      exact heq ▸ H.mul_mem (diagZPow_mem_range_amalgam ℓ r) (upperElem_mem_range_amalgam ℓ _)
    · have hcancel := selfZPow_mul_neg (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) r
      have hw : g₂ 1 1 = -selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r) := by
        have h1 : g₂ 0 0 * (-selfZPow (ℓ : ℤ) (Localization.Away (ℓ : ℤ)) (-r)) = 1 := by
          rw [hr]
          linear_combination hcancel
        exact left_inv_eq_right_inv (mul_comm (g₂ 1 1) (g₂ 0 0) ▸ hdet₂) h1
      have hneg1 : negOneElem (Localization.Away (ℓ : ℤ)) ∈ H := by
        have heq : negOneElem (Localization.Away (ℓ : ℤ)) = sl2StdEmb ℓ (negOneElem ℤ) := by
          dsimp only [negOneElem]
          rw [sl2StdEmb_mkSL2, mkSL2_eq_iff]
          simp
        exact heq ▸ hStd (negOneElem ℤ)
      have heq :
          g₂ = negOneElem _ * diagZPow ℓ r * upperElem (-(selfZPow (ℓ : ℤ) _ (-r) * g₂ 0 1)) := by
        dsimp only [negOneElem, diagZPow, upperElem]
        rw [mkSL2_mul, mkSL2_mul]
        apply sl2_ext
        · simp only [mkSL2_00, hr]
          ring
        · simp only [mkSL2_01]
          linear_combination -g₂ 0 1 * hcancel
        · simp [hg₂_10]
        · simp only [mkSL2_11, hw]
          ring
      exact heq ▸ H.mul_mem (H.mul_mem hneg1 (diagZPow_mem_range_amalgam ℓ r))
        (upperElem_mem_range_amalgam ℓ _)
  have hg₁_mem : g₁ ∈ H := by
    have heq : g₁ = (sl2StdEmb ℓ γ)⁻¹ * g₂ := by simp [g₂]
    exact heq ▸ H.mul_mem (H.inv_mem (hStd γ)) hg₂_mem
  have hg_eq : g = g₁ * (diagZPow ℓ ((k₁ + k₂ : ℕ) : ℤ))⁻¹ := by simp [g₁]
  exact hg_eq ▸ H.mul_mem hg₁_mem (H.inv_mem (diagZPow_mem_range_amalgam ℓ _))

/-! ### 3. Bruhat–Tits Pole Filtration, Ping-Pong Injectivity, and Main Theorem -/

/-- An element $q \in \mathbb{Z}[1/\ell]$ has pole of order at most $\ell^k$ if
$\ell^k q \in \mathbb{Z}$. -/
def BoundedPole (ℓ : ℕ) (k : ℕ) (q : Localization.Away (ℓ : ℤ)) : Prop :=
  ∃ m : ℤ,
    q * algebraMap ℤ (Localization.Away (ℓ : ℤ)) ((ℓ : ℤ) ^ k) =
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) m

/-- An element $q \in \mathbb{Z}[1/\ell]$ has exact pole $\ell^k$ if $\ell^k q = m \in \mathbb{Z}$
with $\ell \nmid m$. -/
def ExactPole (ℓ : ℕ) (k : ℕ) (q : Localization.Away (ℓ : ℤ)) : Prop :=
  ∃ m : ℤ,
    ¬ ((ℓ : ℤ) ∣ m) ∧
      q * algebraMap ℤ (Localization.Away (ℓ : ℤ)) ((ℓ : ℤ) ^ k) =
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) m

/-- The `false`-branch Bruhat–Tits ping-pong state at depth $k \ge 0$ on
$\mathbb{Z}[1/\ell]^2$: bounded pole $\le \ell^k$ in the first coordinate and exact pole $\ell^k$
in the second coordinate. -/
def PingStateF (ℓ : ℕ) (k : ℕ) (p : Localization.Away (ℓ : ℤ) × Localization.Away (ℓ : ℤ)) :
    Prop :=
  BoundedPole ℓ k p.1 ∧ ExactPole ℓ k p.2

/-- The `true`-branch Bruhat–Tits ping-pong state at depth $k \ge 0$ on
$\mathbb{Z}[1/\ell]^2$: exact pole $\ell^{k+1}$ in the first coordinate and bounded pole
$\le \ell^k$ in the second coordinate. -/
def PingStateT (ℓ : ℕ) (k : ℕ) (p : Localization.Away (ℓ : ℤ) × Localization.Away (ℓ : ℤ)) :
    Prop :=
  ExactPole ℓ (k + 1) p.1 ∧ BoundedPole ℓ k p.2

/-- Standard linear action of $\mathrm{SL}_2(R)$ on column vectors $R \times R$. -/
abbrev sl2ActVec {R : Type*} [CommRing R] (g : SL(2, R)) (p : R × R) : R × R :=
  (g 0 0 * p.1 + g 0 1 * p.2, g 1 0 * p.1 + g 1 1 * p.2)

private theorem sl2ActVec_mul {R : Type*} [CommRing R] (g₁ g₂ : SL(2, R)) (p : R × R) :
    sl2ActVec (g₁ * g₂) p = sl2ActVec g₁ (sl2ActVec g₂ p) := by
  ext
  · simp only [sl2_mul_00, sl2_mul_01]
    ring
  · simp only [sl2_mul_10, sl2_mul_11]
    ring

theorem not_boundedPole_zero_of_exactPole_succ {ℓ : ℕ} (hℓ : ℓ ≠ 0) {k : ℕ}
    {q : Localization.Away (ℓ : ℤ)} (hex : ExactPole ℓ (k + 1) q)
    (hbdd : BoundedPole ℓ 0 q) : False := by
  obtain ⟨m, hndvd, hm⟩ := hex
  obtain ⟨n, hn⟩ := hbdd
  simp only [pow_zero, map_one, mul_one] at hn
  rw [hn, ← map_mul] at hm
  have heq : n * (ℓ : ℤ) ^ (k + 1) = m := algebraMap_zInv_injective hℓ hm
  apply hndvd
  rw [← heq, pow_succ]
  exact ⟨n * (ℓ : ℤ) ^ k, by ring⟩

theorem pingStateT_of_pingStateF_sl2ConjEmb {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {k : ℕ}
    {g : SL(2, ℤ)} (hg : g ∉ GammaUpper0 ℓ)
    {p : Localization.Away (ℓ : ℤ) × Localization.Away (ℓ : ℤ)} (hp : PingStateF ℓ k p) :
    PingStateT ℓ k (sl2ActVec (sl2ConjEmb ℓ g) p) := by
  obtain ⟨⟨mu, hmu⟩, ⟨mv, hndvd_v, hmv⟩⟩ := hp
  have hndvd_b : ¬ ((ℓ : ℤ) ∣ g 0 1) := by rwa [mem_gammaUpper0_iff_dvd] at hg
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hmul_inv :
      algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
        IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
    IsLocalization.Away.mul_invSelf (ℓ : ℤ)
  constructor
  · refine ⟨(ℓ : ℤ) * g 0 0 * mu + g 0 1 * mv, ?_, ?_⟩
    · intro hdvd
      have h1 : (ℓ : ℤ) ∣ (ℓ : ℤ) * (g 0 0 * mu) := dvd_mul_right (ℓ : ℤ) _
      rw [mul_assoc] at hdvd
      rcases hpz.dvd_or_dvd ((dvd_add_right h1).mp hdvd) with hb | hv
      · exact hndvd_b hb
      · exact hndvd_v hv
    · dsimp only [sl2ActVec]
      rw [sl2ConjEmb_apply_00, sl2ConjEmb_apply_01, pow_succ]
      simp only [map_mul, map_add, map_pow] at hmu hmv ⊢
      linear_combination
        algebraMap ℤ _ (g 0 0) * algebraMap ℤ _ (ℓ : ℤ) * hmu +
          algebraMap ℤ _ (g 0 1) * hmv +
          algebraMap ℤ _ (g 0 1) * p.2 * (algebraMap ℤ _ (ℓ : ℤ)) ^ k * hmul_inv
  · refine ⟨(ℓ : ℤ) * g 1 0 * mu + g 1 1 * mv, ?_⟩
    dsimp only [sl2ActVec]
    rw [sl2ConjEmb_apply_10, sl2ConjEmb_apply_11]
    simp only [map_add, map_mul, map_pow] at hmu hmv ⊢
    linear_combination
      algebraMap ℤ _ (ℓ : ℤ) * algebraMap ℤ _ (g 1 0) * hmu + algebraMap ℤ _ (g 1 1) * hmv

theorem pingStateF_succ_of_pingStateT_sl2StdEmb {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {k : ℕ}
    {g : SL(2, ℤ)} (hg : g ∉ CongruenceSubgroup.Gamma0 ℓ)
    {p : Localization.Away (ℓ : ℤ) × Localization.Away (ℓ : ℤ)} (hp : PingStateT ℓ k p) :
    PingStateF ℓ (k + 1) (sl2ActVec (sl2StdEmb ℓ g) p) := by
  obtain ⟨⟨mu, hndvd_u, hmu⟩, ⟨mv, hmv⟩⟩ := hp
  have hndvd_c : ¬ ((ℓ : ℤ) ∣ g 1 0) := by rwa [mem_gamma0_iff_dvd] at hg
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  constructor
  · refine ⟨g 0 0 * mu + (ℓ : ℤ) * g 0 1 * mv, ?_⟩
    dsimp only [sl2ActVec]
    rw [sl2StdEmb_apply, sl2StdEmb_apply, pow_succ]
    simp only [map_add, map_mul, map_pow, pow_succ] at hmu hmv ⊢
    linear_combination
      algebraMap ℤ _ (g 0 0) * hmu + algebraMap ℤ _ (ℓ : ℤ) * algebraMap ℤ _ (g 0 1) * hmv
  · refine ⟨g 1 0 * mu + (ℓ : ℤ) * g 1 1 * mv, ?_, ?_⟩
    · intro hdvd
      have h1 : (ℓ : ℤ) ∣ (ℓ : ℤ) * (g 1 1 * mv) := dvd_mul_right (ℓ : ℤ) _
      rw [mul_assoc (ℓ : ℤ)] at hdvd
      rcases hpz.dvd_or_dvd ((dvd_add_left h1).mp hdvd) with hc | hu
      · exact hndvd_c hc
      · exact hndvd_u hu
    · dsimp only [sl2ActVec]
      rw [sl2StdEmb_apply, sl2StdEmb_apply, pow_succ]
      simp only [map_add, map_mul, map_pow, pow_succ] at hmu hmv ⊢
      linear_combination
        algebraMap ℤ _ (g 1 0) * hmu + algebraMap ℤ _ (ℓ : ℤ) * algebraMap ℤ _ (g 1 1) * hmv

private abbrev sl2Fam : Bool → Type := fun _ => SL(2, ℤ)

private theorem pingPong_reduced_word {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (u : Monoid.CoprodI.Word sl2Fam)
    (hred : Monoid.PushoutI.Reduced (sl2AmalgamDiagram ℓ) u) :
    ∀ b : Bool, u.fstIdx = some b →
      ∃ p₀ : Localization.Away (ℓ : ℤ) × Localization.Away (ℓ : ℤ),
        (p₀ = (0, 1) ∨ p₀ = (1, 0)) ∧
        match b with
        | true =>
            ∃ k : ℕ,
              PingStateT ℓ k
                (sl2ActVec (amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI u.prod)) p₀)
        | false =>
            (p₀ = (1, 0) ∧
              PingStateF ℓ 0
                (sl2ActVec (amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI u.prod)) p₀)) ∨
            (∃ k : ℕ,
              PingStateF ℓ (k + 1)
                (sl2ActVec (amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI u.prod)) p₀)) := by
  induction u using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    intro b hb
    simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty] at hb
  | cons i g w hIdx hg1 ih =>
    intro b hb
    rw [Monoid.CoprodI.Word.fstIdx_cons, Option.some.injEq] at hb
    subst hb
    have hg_not_mem : g ∉ (sl2AmalgamDiagram ℓ i).range := hred ⟨i, g⟩ List.mem_cons_self
    have hred_w : Monoid.PushoutI.Reduced (sl2AmalgamDiagram ℓ) w :=
      fun x hx => hred x (List.mem_cons_of_mem _ hx)
    have hprod_eval :
        amalgamToSl2ZInv ℓ
            (Monoid.PushoutI.ofCoprodI
              (Monoid.CoprodI.Word.cons (M := sl2Fam) g w hIdx hg1).prod) =
          amalgamToSl2ZInv ℓ (Monoid.PushoutI.of i g) *
            amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI w.prod) := by
      rw [Monoid.CoprodI.Word.prod_cons, map_mul, map_mul, Monoid.PushoutI.ofCoprodI_of]
    cases hwf : w.fstIdx with
    | none =>
      have hw_empty : w = .empty := by
        cases hlist : w.toList with
        | nil => exact Monoid.CoprodI.Word.ext hlist
        | cons hd tl => simp [Monoid.CoprodI.Word.fstIdx, hlist] at hwf
      subst hw_empty
      have hw_prod :
          amalgamToSl2ZInv ℓ
              (Monoid.PushoutI.ofCoprodI (.empty : Monoid.CoprodI.Word sl2Fam).prod) = 1 := by
        simp [Monoid.CoprodI.Word.prod_empty]
      cases i
      · refine ⟨(1, 0), Or.inr rfl, Or.inl ⟨rfl, ?_⟩⟩
        rw [hprod_eval, hw_prod, mul_one, amalgamToSl2ZInv_of_false]
        have hg0 : g ∉ CongruenceSubgroup.Gamma0 ℓ := by
          rwa [sl2AmalgamDiagram_false, Subgroup.range_subtype] at hg_not_mem
        have hndvd : ¬ ((ℓ : ℤ) ∣ g 1 0) := by rwa [mem_gamma0_iff_dvd] at hg0
        exact ⟨⟨g 0 0, by simp⟩, ⟨g 1 0, hndvd, by simp⟩⟩
      · refine ⟨(0, 1), Or.inl rfl, 0, ?_⟩
        rw [hprod_eval, hw_prod, mul_one, amalgamToSl2ZInv_of_true]
        have hgU : g ∉ GammaUpper0 ℓ := by
          rwa [sl2AmalgamDiagram_true, gamma0SwapHom_range hℓ.ne_zero] at hg_not_mem
        apply pingStateT_of_pingStateF_sl2ConjEmb hℓ hgU
        refine ⟨⟨0, by simp⟩, ⟨1, ?_, by simp⟩⟩
        intro hdvd
        exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (isUnit_of_dvd_one hdvd)
    | some j =>
      have hij : j ≠ i := fun heq => hIdx (heq ▸ hwf)
      obtain ⟨p₀, hp₀_mem, hp₀_state⟩ := ih hred_w j hwf
      cases i
      · have hj : j = true := by
          cases j
          · exact False.elim (hij rfl)
          · rfl
        subst hj
        obtain ⟨k, hk⟩ := hp₀_state
        have hg0 : g ∉ CongruenceSubgroup.Gamma0 ℓ := by
          rwa [sl2AmalgamDiagram_false, Subgroup.range_subtype] at hg_not_mem
        refine ⟨p₀, hp₀_mem, Or.inr ⟨k, ?_⟩⟩
        rw [hprod_eval, sl2ActVec_mul, amalgamToSl2ZInv_of_false]
        exact pingStateF_succ_of_pingStateT_sl2StdEmb hℓ hg0 hk
      · have hj : j = false := by
          cases j
          · rfl
          · exact False.elim (hij rfl)
        subst hj
        have hgU : g ∉ GammaUpper0 ℓ := by
          rwa [sl2AmalgamDiagram_true, gamma0SwapHom_range hℓ.ne_zero] at hg_not_mem
        rcases hp₀_state with ⟨_, hk0⟩ | ⟨k, hk⟩
        · refine ⟨p₀, hp₀_mem, 0, ?_⟩
          rw [hprod_eval, sl2ActVec_mul, amalgamToSl2ZInv_of_true]
          exact pingStateT_of_pingStateF_sl2ConjEmb hℓ hgU hk0
        · refine ⟨p₀, hp₀_mem, k + 1, ?_⟩
          rw [hprod_eval, sl2ActVec_mul, amalgamToSl2ZInv_of_true]
          exact pingStateT_of_pingStateF_sl2ConjEmb hℓ hgU hk

private theorem normalWord_reduced {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {H : Type*} [Group H] {φ : ∀ i, H →* G i}
    {d : Monoid.PushoutI.NormalWord.Transversal φ} (w : Monoid.PushoutI.NormalWord d) :
    Monoid.PushoutI.Reduced φ w.toWord := by
  intro l hl hmem
  have hnorm : l.2 ∈ d.set l.1 := w.normalized l.1 l.2 hl
  have hne1 : l.2 ≠ 1 := w.ne_one l hl
  have hinj := (d.compl l.1).1
  have hpair :
      (⟨l.2, hmem⟩, ⟨1, d.one_mem l.1⟩) =
        ((⟨1, Subgroup.one_mem _⟩, ⟨l.2, hnorm⟩) : ↥(φ l.1).range × ↥(d.set l.1)) :=
    hinj (by simp)
  have h1 : l.2 = 1 := by
    simpa using congr_arg (fun p => (p.2 : G l.1)) hpair.symm
  exact hne1 h1

/-- The universal homomorphism `amalgamToSl2ZInv ℓ` is injective for every prime $\ell$. -/
theorem amalgamToSl2ZInv_injective {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    Function.Injective (amalgamToSl2ZInv ℓ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨d⟩ :=
    Monoid.PushoutI.NormalWord.transversal_nonempty (sl2AmalgamDiagram ℓ)
      (sl2AmalgamDiagram_injective hℓ.ne_zero)
  let w : Monoid.PushoutI.NormalWord d := Monoid.PushoutI.NormalWord.equiv x
  have hprod : w.prod = x := Monoid.PushoutI.NormalWord.equiv.symm_apply_apply x
  have hred := normalWord_reduced w
  have heval_eq :
      amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI w.toWord.prod) =
        sl2StdEmb ℓ (w.head⁻¹).1 := by
    rw [← hprod, Monoid.PushoutI.NormalWord.prod, map_mul, amalgamToSl2ZInv_base] at hx
    apply mul_left_cancel (a := sl2StdEmb ℓ w.head.1)
    rw [hx, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
  have hw_empty : w.toWord = .empty := by
    cases hwf : w.toWord.fstIdx with
    | none =>
      cases hlist : w.toWord.toList with
      | nil => exact Monoid.CoprodI.Word.ext hlist
      | cons hd tl => simp [Monoid.CoprodI.Word.fstIdx, hlist] at hwf
    | some b =>
      exfalso
      obtain ⟨p₀, hp₀_mem, hp₀_state⟩ := pingPong_reduced_word hℓ w.toWord hred b hwf
      rw [heval_eq] at hp₀_state
      let h₀ := w.head⁻¹
      have hbdd_act :
          BoundedPole ℓ 0 (sl2ActVec (sl2StdEmb ℓ h₀.1) p₀).1 ∧
          BoundedPole ℓ 0 (sl2ActVec (sl2StdEmb ℓ h₀.1) p₀).2 := by
        rcases hp₀_mem with rfl | rfl
        · exact ⟨⟨h₀.1 0 1, by simp⟩, ⟨h₀.1 1 1, by simp⟩⟩
        · exact ⟨⟨h₀.1 0 0, by simp⟩, ⟨h₀.1 1 0, by simp⟩⟩
      cases b
      · rcases hp₀_state with ⟨rfl, _, hex0⟩ | ⟨k, _, hexk⟩
        · obtain ⟨m, hndvd, hm⟩ := hex0
          simp only [sl2StdEmb_apply, mul_one, mul_zero, add_zero, pow_zero, map_one] at hm
          have heq_m : h₀.1 1 0 = m := algebraMap_zInv_injective hℓ.ne_zero hm
          exact hndvd (heq_m ▸ (mem_gamma0_iff_dvd).mp h₀.2)
        · exact not_boundedPole_zero_of_exactPole_succ hℓ.ne_zero hexk hbdd_act.2
      · obtain ⟨k, hexk, _⟩ := hp₀_state
        exact not_boundedPole_zero_of_exactPole_succ hℓ.ne_zero hexk hbdd_act.1
  have hx_base : x = Monoid.PushoutI.base (sl2AmalgamDiagram ℓ) w.head := by
    rw [← hprod, Monoid.PushoutI.NormalWord.prod, hw_empty, Monoid.CoprodI.Word.prod_empty,
      map_one, mul_one]
  rw [hx_base, amalgamToSl2ZInv_base] at hx
  have hhead : w.head = 1 :=
    Subtype.ext (sl2StdEmb_injective hℓ.ne_zero (hx.trans (map_one (sl2StdEmb ℓ)).symm))
  rw [hx_base, hhead, map_one]

/-- The universal homomorphism `amalgamToSl2ZInv ℓ` is bijective for every prime $\ell$. -/
theorem amalgamToSl2ZInv_bijective {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    Function.Bijective (amalgamToSl2ZInv ℓ) :=
  ⟨amalgamToSl2ZInv_injective hℓ, amalgamToSl2ZInv_surjective hℓ⟩

/-- **Serre–Ihara Amalgam Decomposition of $\mathrm{SL}_2(\mathbb{Z}[1/\ell])$**:
for every prime $\ell$, the degeneracy embeddings induce a canonical group isomorphism
$\mathrm{SL}_2(\mathbb{Z}) *_{\Gamma_0(\ell)} \mathrm{SL}_2(\mathbb{Z}) \xrightarrow{\sim}
\mathrm{SL}_2(\mathbb{Z}[1/\ell])$. -/
noncomputable def sl2ZInvEquivAmalgam {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    Monoid.PushoutI (sl2AmalgamDiagram ℓ) ≃* SL(2, Localization.Away (ℓ : ℤ)) :=
  MulEquiv.ofBijective (amalgamToSl2ZInv ℓ) (amalgamToSl2ZInv_bijective hℓ)

theorem sl2ZInv_equiv_amalgam_apply {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (x : Monoid.PushoutI (sl2AmalgamDiagram ℓ)) :
    sl2ZInvEquivAmalgam hℓ x = amalgamToSl2ZInv ℓ x := rfl

/-! ### 4. Concrete Witnesses at $\ell = 2, 3$ and Composite Sharpness at $\ell = 6$ -/

/-- Witness 1 for `GammaUpper0`: $\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} \in \Gamma^0(2)$. -/
theorem lowerTwo_mem_gammaUpper0_two : ModularGroup.T ^ (2 : ℤ) ∈ GammaUpper0 2 := by
  rw [mem_gammaUpper0_iff_dvd, ModularGroup.coe_T_zpow]
  exact ⟨1, rfl⟩

/-- Witness 2 for `GammaUpper0`: $\begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix} \in \Gamma^0(3)$. -/
theorem upperThree_mem_gammaUpper0_three : ModularGroup.T ^ (3 : ℤ) ∈ GammaUpper0 3 := by
  rw [mem_gammaUpper0_iff_dvd, ModularGroup.coe_T_zpow]
  exact ⟨1, rfl⟩

/-- Witness 1 for `BoundedPole` at $\ell = 2$: $2^{-1} \in \mathbb{Z}[1/2]$ has pole $\le 2^1$. -/
theorem boundedPole_two_invSelf :
    BoundedPole 2 1 (IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)) := by
  refine ⟨1, ?_⟩
  rw [pow_one, map_one, mul_comm]
  exact IsLocalization.Away.mul_invSelf (2 : ℤ)

/-- Witness 2 for `BoundedPole` at $\ell = 3$: $3^{-1} \in \mathbb{Z}[1/3]$ has pole $\le 3^1$. -/
theorem boundedPole_three_invSelf :
    BoundedPole 3 1 (IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) := by
  refine ⟨1, ?_⟩
  rw [pow_one, map_one, mul_comm]
  exact IsLocalization.Away.mul_invSelf (3 : ℤ)

/-- Witness 1 for `ExactPole` at $\ell = 2$: $2^{-1} \in \mathbb{Z}[1/2]$ has exact pole $2^1$. -/
theorem exactPole_two_invSelf :
    ExactPole 2 1 (IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)) := by
  refine ⟨1, by decide, ?_⟩
  rw [pow_one, map_one, mul_comm]
  exact IsLocalization.Away.mul_invSelf (2 : ℤ)

/-- Witness 2 for `ExactPole` at $\ell = 3$: $3^{-2} \in \mathbb{Z}[1/3]$ has exact pole $3^2$. -/
theorem exactPole_three_invSelf_sq :
    ExactPole 3 2
      ((IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) ^ 2) := by
  have hmul :
      algebraMap ℤ (Localization.Away (3 : ℤ)) (3 : ℤ) *
        IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ) = 1 :=
    IsLocalization.Away.mul_invSelf (3 : ℤ)
  refine ⟨1, by decide, ?_⟩
  rw [map_pow, map_one]
  linear_combination
    (1 + algebraMap ℤ _ (3 : ℤ) * IsLocalization.Away.invSelf (3 : ℤ)) * hmul

/-- Witness 1 for `PingStateF` at $\ell = 2$. -/
theorem pingStateF_two_witness :
    PingStateF 2 0 ((0, 1) : Localization.Away (2 : ℤ) × Localization.Away (2 : ℤ)) :=
  ⟨⟨0, by simp⟩, ⟨1, by decide, by simp⟩⟩

/-- Witness 2 for `PingStateF` at $\ell = 3$. -/
theorem pingStateF_three_witness :
    PingStateF 3 1
      ((1, IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ))) :=
  ⟨⟨3, by simp⟩,
    ⟨1, by decide, by
      rw [pow_one, map_one, mul_comm]
      exact IsLocalization.Away.mul_invSelf (3 : ℤ)⟩⟩

/-- Witness 1 for `PingStateT` at $\ell = 2$. -/
theorem pingStateT_two_witness :
    PingStateT 2 0
      ((IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ), 1)) :=
  ⟨exactPole_two_invSelf, ⟨1, by simp⟩⟩

/-- Witness 2 for `PingStateT` at $\ell = 3$. -/
theorem pingStateT_three_witness :
    PingStateT 3 1
      (((IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) ^ 2,
        IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ))) :=
  ⟨exactPole_three_invSelf_sq, boundedPole_three_invSelf⟩

/-- Length-$2$ Bruhat–Tits reduced word witness at $\ell = 2$:
$S \cdot \alpha_2(T) \in \mathrm{SL}_2(\mathbb{Z}[1/2])$ is not in $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem bruhatTitsWord_two_not_mem_stdRange :
    amalgamToSl2ZInv 2
        (Monoid.PushoutI.of false ModularGroup.S * Monoid.PushoutI.of true ModularGroup.T) ∉
      (sl2StdEmb 2).range := by
  rintro ⟨g, hg⟩
  have h11 :
      sl2StdEmb 2 g 1 1 =
        amalgamToSl2ZInv 2
          (Monoid.PushoutI.of false ModularGroup.S * Monoid.PushoutI.of true ModularGroup.T)
          1 1 := by
    rw [hg]
  rw [map_mul, amalgamToSl2ZInv_of_false, amalgamToSl2ZInv_of_true, sl2_mul_11] at h11
  have hS10 : ModularGroup.S 1 0 = 1 := rfl
  have hS11 : ModularGroup.S 1 1 = 0 := rfl
  have hT01 : ModularGroup.T 0 1 = 1 := rfl
  have hT11 : ModularGroup.T 1 1 = 1 := rfl
  rw [sl2StdEmb_apply, sl2StdEmb_apply, sl2StdEmb_apply, sl2ConjEmb_apply_01,
    sl2ConjEmb_apply_11, hS10, hS11, hT01, hT11, map_one, map_zero, one_mul, one_mul,
    zero_mul, add_zero] at h11
  refine not_boundedPole_zero_of_exactPole_succ (by decide : 2 ≠ 0) exactPole_two_invSelf
    ⟨g 1 1, ?_⟩
  rw [pow_zero, map_one, mul_one]
  exact h11.symm

/-- Length-$3$ Bruhat–Tits reduced word witness at $\ell = 3$:
$\alpha_3(T) \cdot S \cdot \alpha_3(T) \in \mathrm{SL}_2(\mathbb{Z}[1/3])$ has exact pole $3^2$ and
lies outside $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem bruhatTitsWord_three_not_mem_stdRange :
    amalgamToSl2ZInv 3
        (Monoid.PushoutI.of true ModularGroup.T *
          Monoid.PushoutI.of false ModularGroup.S *
          Monoid.PushoutI.of true ModularGroup.T) ∉
      (sl2StdEmb 3).range := by
  rintro ⟨g, hg⟩
  let M :=
    amalgamToSl2ZInv 3
      (Monoid.PushoutI.of true ModularGroup.T *
        Monoid.PushoutI.of false ModularGroup.S *
        Monoid.PushoutI.of true ModularGroup.T)
  have hT_not : ModularGroup.T ∉ GammaUpper0 3 := by
    rw [mem_gammaUpper0_iff_dvd, ModularGroup.coe_T]
    decide
  have hS_not : ModularGroup.S ∉ CongruenceSubgroup.Gamma0 3 := by
    rw [mem_gamma0_iff_dvd, ModularGroup.coe_S]
    decide
  have hp1 : PingStateT 3 0 (sl2ActVec (sl2ConjEmb 3 ModularGroup.T) (0, 1)) :=
    pingStateT_of_pingStateF_sl2ConjEmb Nat.prime_three hT_not
      ⟨⟨0, by simp⟩, ⟨1, by decide, by simp⟩⟩
  have hp2 :
      PingStateF 3 1
        (sl2ActVec (sl2StdEmb 3 ModularGroup.S)
          (sl2ActVec (sl2ConjEmb 3 ModularGroup.T) (0, 1))) :=
    pingStateF_succ_of_pingStateT_sl2StdEmb Nat.prime_three hS_not hp1
  have hp3 : PingStateT 3 1 (sl2ActVec M (0, 1)) := by
    have hM :
        sl2ActVec M (0, 1) =
          sl2ActVec (sl2ConjEmb 3 ModularGroup.T)
            (sl2ActVec (sl2StdEmb 3 ModularGroup.S)
              (sl2ActVec (sl2ConjEmb 3 ModularGroup.T) (0, 1))) := by
      dsimp only [M]
      rw [map_mul, map_mul, amalgamToSl2ZInv_of_true, amalgamToSl2ZInv_of_false,
        mul_assoc, sl2ActVec_mul, sl2ActVec_mul]
    rw [hM]
    exact pingStateT_of_pingStateF_sl2ConjEmb Nat.prime_three hT_not hp2
  have hgM : sl2StdEmb 3 g = M := hg
  rw [← hgM] at hp3
  exact not_boundedPole_zero_of_exactPole_succ (by decide : 3 ≠ 0) hp3.1
    ⟨g 0 1, by simp only [sl2StdEmb_apply, mul_zero, mul_one, zero_add, pow_zero, map_one]⟩

/-- Concrete evaluation of the Serre–Ihara amalgam isomorphism at $\ell = 2$ on $\alpha_2(T)$. -/
theorem sl2ZInv_equiv_amalgam_two_of_true :
    sl2ZInvEquivAmalgam Nat.prime_two (Monoid.PushoutI.of true ModularGroup.T) =
      sl2ConjEmb 2 ModularGroup.T := by
  rw [sl2ZInv_equiv_amalgam_apply, amalgamToSl2ZInv_of_true]

/-- Concrete evaluation of the Serre–Ihara amalgam isomorphism at $\ell = 3$ on $S$. -/
theorem sl2ZInv_equiv_amalgam_three_of_false :
    sl2ZInvEquivAmalgam Nat.prime_three (Monoid.PushoutI.of false ModularGroup.S) =
      sl2StdEmb 3 ModularGroup.S := by
  rw [sl2ZInv_equiv_amalgam_apply, amalgamToSl2ZInv_of_false]

/-- **Sharpness of Primality of $\ell$**: at the composite integer $\ell = 6 = 2 \cdot 3$, the
universal homomorphism
$\mathrm{SL}_2(\mathbb{Z}) *_{\Gamma_0(6)} \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{SL}_2(\mathbb{Z}[1/6])$ is **not** injective (reflecting the nontrivial $1$-cycles in the
product building $T_2 \times T_3$). -/
theorem not_injective_amalgamToSl2ZInv_six :
    ¬ Function.Injective (amalgamToSl2ZInv 6) := by
  intro hinj
  let a1 : SL(2, ℤ) := mkSL2 (-1) 0 2 (-1) (by ring)
  let b1 : SL(2, ℤ) := upperElem 3
  have ha1_ne : a1 ≠ 1 := fun h => absurd (congr_arg (· 1 0) h) (by decide)
  have hb1_ne : b1 ≠ 1 := fun h => absurd (congr_arg (· 0 1) h) (by decide)
  let u6 : Monoid.CoprodI.Word sl2Fam :=
    { toList := [⟨false, a1⟩, ⟨true, b1⟩, ⟨false, a1⟩, ⟨true, b1⟩, ⟨false, a1⟩, ⟨true, b1⟩]
      ne_one := by
        rintro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ha1_ne
        · exact hb1_ne
        · exact ha1_ne
        · exact hb1_ne
        · exact ha1_ne
        · exact hb1_ne
      chain_ne := by decide }
  have hred6 : Monoid.PushoutI.Reduced (sl2AmalgamDiagram 6) u6 := by
    intro l hl
    simp only [u6, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hrF : (sl2AmalgamDiagram 6 false).range = CongruenceSubgroup.Gamma0 6 := by
      rw [sl2AmalgamDiagram_false, Subgroup.range_subtype]
    have hrT : (sl2AmalgamDiagram 6 true).range = GammaUpper0 6 := by
      rw [sl2AmalgamDiagram_true, gamma0SwapHom_range (by decide : 6 ≠ 0)]
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrF, mem_gamma0_iff_dvd]
      decide
    · rw [hrT, mem_gammaUpper0_iff_dvd]
      decide
    · rw [hrF, mem_gamma0_iff_dvd]
      decide
    · rw [hrT, mem_gammaUpper0_iff_dvd]
      decide
    · rw [hrF, mem_gamma0_iff_dvd]
      decide
    · rw [hrT, mem_gammaUpper0_iff_dvd]
      decide
  have hmap1 : amalgamToSl2ZInv 6 (Monoid.PushoutI.ofCoprodI u6.prod) = 1 := by
    have hmul6 :
        algebraMap ℤ (Localization.Away (6 : ℤ)) (6 : ℤ) *
          IsLocalization.Away.invSelf (S := Localization.Away (6 : ℤ)) (6 : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (6 : ℤ)
    let inv6 := IsLocalization.Away.invSelf (S := Localization.Away (6 : ℤ)) (6 : ℤ)
    have h6 : (6 : Localization.Away (6 : ℤ)) * inv6 = 1 := by simpa [inv6] using hmul6
    have hb1_eq : sl2ConjEmb 6 b1 = mkSL2 1 (3 * inv6) 0 1 (by ring) := by
      apply sl2_ext
      · rw [sl2ConjEmb_apply_00]
        simp [b1, upperElem]
      · rw [sl2ConjEmb_apply_01]
        simp [b1, upperElem, inv6]
      · rw [sl2ConjEmb_apply_10]
        simp [b1, upperElem]
      · rw [sl2ConjEmb_apply_11]
        simp [b1, upperElem]
    let M0 : SL(2, Localization.Away (6 : ℤ)) :=
      mkSL2 (-1) (-(3 * inv6)) 2 0 (by linear_combination h6)
    have hpair : sl2StdEmb 6 a1 * sl2ConjEmb 6 b1 = M0 := by
      dsimp only [a1]
      rw [sl2StdEmb_mkSL2, hb1_eq]
      simp only [map_one, map_zero, map_neg, map_ofNat]
      rw [mkSL2_mul]
      apply sl2_ext
      · simp only [M0, mkSL2_00]
        ring
      · simp only [M0, mkSL2_01]
        ring
      · simp only [M0, mkSL2_10]
        ring
      · simp only [M0, mkSL2_11]
        linear_combination h6
    simp only [u6, Monoid.CoprodI.Word.prod, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, Monoid.PushoutI.ofCoprodI_of, amalgamToSl2ZInv_of_false,
      amalgamToSl2ZInv_of_true]
    have hprod :
        sl2StdEmb 6 a1 *
          (sl2ConjEmb 6 b1 *
            (sl2StdEmb 6 a1 *
              (sl2ConjEmb 6 b1 * (sl2StdEmb 6 a1 * sl2ConjEmb 6 b1)))) =
          M0 * (M0 * M0) := by
      calc
        sl2StdEmb 6 a1 *
            (sl2ConjEmb 6 b1 *
              (sl2StdEmb 6 a1 *
                (sl2ConjEmb 6 b1 * (sl2StdEmb 6 a1 * sl2ConjEmb 6 b1))))
            = (sl2StdEmb 6 a1 * sl2ConjEmb 6 b1) *
                ((sl2StdEmb 6 a1 * sl2ConjEmb 6 b1) *
                  (sl2StdEmb 6 a1 * sl2ConjEmb 6 b1)) := by group
        _ = M0 * (M0 * M0) := by rw [hpair]
    rw [hprod]
    dsimp only [M0]
    rw [mkSL2_mul, mkSL2_mul]
    apply sl2_ext
    · simp only [mkSL2_00, sl2_one_00]
      linear_combination 2 * h6
    · simp only [mkSL2_01, sl2_one_01]
      linear_combination 3 * inv6 * h6
    · simp only [mkSL2_10, sl2_one_10]
      linear_combination -2 * h6
    · simp only [mkSL2_11, sl2_one_11]
      linear_combination h6
  have hw1 : Monoid.PushoutI.ofCoprodI u6.prod = 1 :=
    hinj (hmap1.trans (map_one (amalgamToSl2ZInv 6)).symm)
  have hempty : u6 = .empty :=
    hred6.eq_empty_of_mem_range (sl2AmalgamDiagram_injective (by decide))
      ⟨1, by rw [map_one, hw1]⟩
  have hlen := congr_arg (List.length ∘ Monoid.CoprodI.Word.toList) hempty
  simp [u6, Monoid.CoprodI.Word.empty] at hlen

end ModularityLifting.IharaCongruence.TreeAmalgam
