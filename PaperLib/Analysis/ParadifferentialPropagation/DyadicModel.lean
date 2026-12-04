module

public import PaperLib.Analysis.ParadifferentialPropagation.SymbolicCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.MeanInequalities

/-!
# Infinite-Dimensional Dyadic Sequence Realization and Paralinearization Ceiling

This module constructs an infinite-dimensional dyadic sequence realization on `ℕ → ℂ` of the
limited-regularity paradifferential symbolic calculus from
`PaperLib.Analysis.ParadifferentialPropagation.SymbolicCalculus`, proving the sharp Bony
paralinearization regularity ceiling and providing concrete negative non-tautology witnesses:

- `Microlocal.dyadicSeqScale`: infinite-dimensional dyadic extended $\ell^2$-Sobolev scale on
  `ℕ → ℂ` over phase space `ℕ` with gauge
  $\|u\|_{H^s} = (\sum_{j=0}^\infty 2^{2 s j} \|u_j\|_{\mathrm{e}}^2)^{1/2} \in [0, \infty]$.
- `Microlocal.dyadicMulOp`, `Microlocal.dyadicSymbolSubmodule`, `Microlocal.dyadicDiagAdjoint`,
  `Microlocal.dyadicParadiffCalculus`, and `Microlocal.hasParadiffPoissonBracket_dyadic`: bounded
  dyadic multiplier symbols $\Gamma^m(\mathbb{N})$, diagonal formal adjoints, and limited-regularity
  paradifferential calculi for every $\rho > 0$ (with Poisson-bracket refinement for $\rho > 1$).
- `Microlocal.dyadicEllipticSymbol`, `Microlocal.dyadicRoughRemainder`,
  `Microlocal.dyadicCeilingSolution`, and `Microlocal.exists_dyadic_paralinearization_ceiling`:
  rough paralinearization remainder $E_\rho : H^0 \to H^\rho$ and nonzero solution $u \in H^0$ of
  $T^{(m)}(p) u + E_\rho u = 0$ satisfying $u \in H^{\rho + m}$ yet $\|u\|_{H^{\theta + m}} =
  \infty$ for every $\theta > \rho$, together with negative non-tautology witnesses for left/right
  parametrices and sub-unit Poisson-bracket refinements.

## Main declarations

- `Microlocal.dyadicSeqScale`, `Microlocal.dyadicMulOp`, `Microlocal.dyadicSymbolSubmodule`,
  `Microlocal.dyadicDiagAdjoint`: dyadic extended $\ell^2$-Sobolev scale, multiplier operators,
  order-$m$ symbol submodules, and conjugate-linear diagonal formal adjoint on `ℕ → ℂ`.
- `Microlocal.dyadicParadiffCalculus`, `Microlocal.hasParadiffPoissonBracket_dyadic`:
  infinite-dimensional dyadic `ParadiffCalculus` for $\rho > 0$ and Poisson-bracket refinement for
  $\rho > 1$.
- `Microlocal.dyadicEllipticSymbol`, `Microlocal.dyadicRoughRemainder`,
  `Microlocal.dyadicCeilingSolution`, `Microlocal.exists_dyadic_paralinearization_ceiling`:
  canonical elliptic symbol, rank-one rough paralinearization remainder, and sharp
  $H^{\rho + m}$ ceiling witness.
- `Microlocal.not_isLeftParametrixMod_zero_dyadicSeqScale`,
  `Microlocal.not_hasParadiffPoissonBracket_of_le_one`,
  `Microlocal.not_isRightParametrixMod_zero_dyadicSeqScale`: negative non-tautology witnesses.
-/

public section

open scoped ENNReal NNReal Topology

namespace Microlocal

/-! ### Infinite-Dimensional Dyadic Sequence Realization and Paralinearization Ceiling -/

section DyadicRealization

private noncomputable def dyadicSobolevGauge (s : ℝ) (u : ℕ → ℂ) : ℝ≥0∞ :=
  (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ)

private lemma dyadicSobolevGauge_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (u : ℕ → ℂ) :
    dyadicSobolevGauge s₁ u ≤ dyadicSobolevGauge s₂ u := by
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith

private lemma dyadicSobolevGauge_add_le (s : ℝ) (u v : ℕ → ℂ) :
    dyadicSobolevGauge s (u + v) ≤ dyadicSobolevGauge s u + dyadicSobolevGauge s v := by
  let f : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * ‖u j‖ₑ
  let g : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * ‖v j‖ₑ
  have hsq (w : ℕ → ℂ) (j : ℕ) :
      (ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * ‖w j‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖w j‖ₑ ^ 2 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ENNReal.rpow_two, sq,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show s * (j : ℝ) + s * (j : ℝ) = 2 * s * (j : ℝ) by ring]
  have huv (j : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖(u + v) j‖ₑ ^ 2 ≤ (f j + g j) ^ (2 : ℝ) := by
    rw [← hsq (u + v) j]; refine ENNReal.rpow_le_rpow ?_ (by norm_num); rw [Pi.add_apply]
    calc ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * ‖u j + v j‖ₑ
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * (‖u j‖ₑ + ‖v j‖ₑ) :=
          mul_le_mul_of_nonneg_left (eNorm_add_le (u j) (v j)) zero_le
      _ = f j + g j := mul_add _ _ _
  calc dyadicSobolevGauge s (u + v)
      ≤ (∑' j : ℕ, (f j + g j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (tsum_le_tsum huv) (by norm_num)
    _ ≤ (∑' j : ℕ, f j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' j : ℕ, g j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.Lp_add_le_tsum f g (by norm_num)
    _ = dyadicSobolevGauge s u + dyadicSobolevGauge s v := by
        dsimp only [f, g, dyadicSobolevGauge]; simp_rw [hsq]

private lemma dyadicSobolevGauge_smul (s : ℝ) (c : ℂ) (u : ℕ → ℂ) :
    dyadicSobolevGauge s (c • u) = ‖c‖ₑ * dyadicSobolevGauge s u := by
  dsimp only [dyadicSobolevGauge]
  have hterm (j : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖(c • u) j‖ₑ ^ 2 =
      ‖c‖ₑ ^ 2 * (ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) := by
    rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow, mul_left_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Infinite-dimensional dyadic extended $\ell^2$-Sobolev scale on `ℕ → ℂ` over phase space `ℕ`,
with $\|u\|_{H^s} = (\sum_{j=0}^\infty 2^{2 s j} \|u_j\|_{\mathrm{e}}^2)^{1/2} \in [0, \infty]$ and
global wavefront indicator $\mathrm{WF}^s(u) = \emptyset$ when $\|u\|_{H^s} < \infty$ and
$\mathbb{N}$ when $\|u\|_{H^s} = \infty$. -/
noncomputable def dyadicSeqScale : ExtendedSobolevScale ℕ (ℕ → ℂ) where
  eSobolevNorm s u :=
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  wavefrontSet s u := {_q : ℕ |
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ⊤}
  eSobolevNorm_zero s := by simp
  eSobolevNorm_add_le s u v := dyadicSobolevGauge_add_le s u v
  eSobolevNorm_smul s c u := dyadicSobolevGauge_smul s c u
  eSobolevNorm_mono _ _ hs u := dyadicSobolevGauge_mono hs u
  wavefrontSet_mono _ _ hs u _ hq := top_unique (hq ▸ dyadicSobolevGauge_mono hs u)
  wavefrontSet_zero s := by
    have h0 : dyadicSobolevGauge s 0 = 0 := by simp [dyadicSobolevGauge]
    ext q; change dyadicSobolevGauge s 0 = ⊤ ↔ False; simp [h0]
  wavefrontSet_add_subset s u v _ hq := by
    change dyadicSobolevGauge s (u + v) = ⊤ at hq
    by_contra hnot; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    exact ENNReal.add_ne_top.mpr hnot (top_unique (hq ▸ dyadicSobolevGauge_add_le s u v))
  wavefrontSet_smul_subset s c u _ hq := by
    change dyadicSobolevGauge s (c • u) = ⊤ at hq; change dyadicSobolevGauge s u = ⊤
    by_contra hu; exact ENNReal.mul_ne_top eNorm_ne_top hu (dyadicSobolevGauge_smul s c u ▸ hq)
  wavefrontSet_eq_empty_iff s u :=
    ⟨fun hemp htop ↦ Set.eq_empty_iff_forall_notMem.mp hemp 0 htop,
     fun hne ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ hq ↦ hne hq⟩

/-- Evaluation formula for the extended $\ell^2$-Sobolev norm of `dyadicSeqScale`. -/
@[simp, grind =]
lemma dyadicSeqScale_eSobolevNorm_apply (s : ℝ) (u : ℕ → ℂ) :
    dyadicSeqScale.eSobolevNorm s u =
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by rfl

/-- Definitional formula for the extended Sobolev gauge of `dyadicSeqScale`. -/
lemma dyadicSeqScale_def :
    dyadicSeqScale.eSobolevNorm = fun (s : ℝ) (u : ℕ → ℂ) ↦
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by rfl

/-- Coordinate lower bound $\|u_0\|_{\mathrm{e}} \le \|u\|_{H^s}$ at $j = 0$ on `dyadicSeqScale`. -/
lemma enorm_zero_le_dyadicSeqScale (s : ℝ) (u : ℕ → ℂ) :
    ‖u 0‖ₑ ≤ dyadicSeqScale.eSobolevNorm s u := by
  have hle := le_tsum (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) 0
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ (2 * s * ((0 : ℕ) : ℝ))) * ‖u 0‖ₑ ^ 2 = ‖u 0‖ₑ ^ 2 := by simp
  rw [h0] at hle; rw [dyadicSeqScale_eSobolevNorm_apply]
  calc ‖u 0‖ₑ = (‖u 0‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by norm_num)

/-- Pointwise multiplier operator $(M_a u)_j = a_j u_j$ as a $\mathbb{C}$-linear map from symbols
`ℕ → ℂ` to endomorphisms of `ℕ → ℂ`. -/
noncomputable def dyadicMulOp : (ℕ → ℂ) →ₗ[ℂ] ((ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) where
  toFun a :=
    { toFun := fun u j ↦ a j * u j
      map_add' := fun _ _ ↦ by ext j; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext j; simp [mul_left_comm] }
  map_add' _ _ := by ext u j; simp [add_mul]
  map_smul' _ _ := by ext u j; simp [mul_assoc]

/-- Coordinatewise evaluation `(dyadicMulOp a u) j = a j * u j`. -/
@[simp, grind =]
lemma dyadicMulOp_apply (a u : ℕ → ℂ) (j : ℕ) : dyadicMulOp a u j = a j * u j := by rfl

/-- Functional formula for the dyadic multiplier operator `dyadicMulOp a`. -/
lemma dyadicMulOp_def (a : ℕ → ℂ) : ⇑(dyadicMulOp a) = fun u j ↦ a j * u j := by rfl

/-- Order-$m$ dyadic multiplier symbol submodule
$\Gamma^m(\mathbb{N}) = \{a : \mathbb{N} \to \mathbb{C} \mid \exists C \ge 0,\;
\|a_j\|_{\mathrm{e}} \le C \, 2^{m j}\}$. -/
noncomputable def dyadicSymbolSubmodule (m : ℝ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {a : ℕ → ℂ | ∃ C : ℝ≥0, ∀ j : ℕ,
    ‖a j‖ₑ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ)))}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨CA, hCA⟩; rcases hb with ⟨CB, hCB⟩
    refine ⟨CA + CB, fun j ↦ ?_⟩
    calc ‖(a + b) j‖ₑ ≤ ‖a j‖ₑ + ‖b j‖ₑ := eNorm_add_le (a j) (b j)
      _ ≤ CA * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ))) +
            CB * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ))) := add_le_add (hCA j) (hCB j)
      _ = ↑(CA + CB) * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ))) := by rw [ENNReal.coe_add, add_mul]
  smul_mem' c {a} ha := by
    rcases ha with ⟨CA, hCA⟩
    refine ⟨‖c‖₊ * CA, fun j ↦ ?_⟩
    calc ‖(c • a) j‖ₑ = ‖c‖ₑ * ‖a j‖ₑ := by rw [Pi.smul_apply, smul_eq_mul, eNorm_mul]
      _ ≤ ‖c‖ₑ * (CA * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hCA j) zero_le
      _ = ↑(‖c‖₊ * CA) * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ))) := by
          rw [ENNReal.coe_mul, ← mul_assoc, eNorm_eq_nnNorm]

/-- Membership characterization for the dyadic symbol submodule `dyadicSymbolSubmodule m`. -/
@[simp, grind =]
lemma mem_dyadicSymbolSubmodule_iff (m : ℝ) (a : ℕ → ℂ) :
    a ∈ dyadicSymbolSubmodule m ↔ ∃ C : ℝ≥0, ∀ j : ℕ,
      ‖a j‖ₑ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ))) := Iff.rfl

/-- Carrier set equality for `dyadicSymbolSubmodule m`. -/
lemma dyadicSymbolSubmodule_def (m : ℝ) :
    (dyadicSymbolSubmodule m : Set (ℕ → ℂ)) = {a : ℕ → ℂ | ∃ C : ℝ≥0, ∀ j : ℕ,
      ‖a j‖ₑ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ)))} := by rfl

/-- Pointwise multiplier boundedness $M_a \in \mathcal{L}^m$ for $a \in \Gamma^m(\mathbb{N})$. -/
theorem dyadicMulOp_mem_boundedOpSubmodule {m : ℝ} {a : ℕ → ℂ} (ha : a ∈ dyadicSymbolSubmodule m) :
    dyadicMulOp a ∈ dyadicSeqScale.boundedOpSubmodule m := by
  rcases ha with ⟨C, hC⟩; rw [ExtendedSobolevScale.mem_boundedOpSubmodule_iff]; intro s
  have hb (u : ℕ → ℂ) :
      dyadicSeqScale.eSobolevNorm (s - m) (dyadicMulOp a u) ≤
        C * dyadicSeqScale.eSobolevNorm s u := by
    have hterm (j : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (s - m) * (j : ℝ))) * ‖dyadicMulOp a u j‖ₑ ^ 2 ≤
          (C : ℝ≥0∞) ^ 2 * (ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) := by
      rw [dyadicMulOp_apply, eNorm_mul, mul_pow, ← mul_assoc]
      have hsq : ‖a j‖ₑ ^ 2 ≤ (C : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * m * (j : ℝ))) := by
        calc ‖a j‖ₑ ^ 2 ≤ (C * ENNReal.ofReal ((2 : ℝ) ^ (m * (j : ℝ)))) ^ 2 :=
              pow_le_pow_left' (hC j) 2
          _ = (C : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * m * (j : ℝ))) := by
              rw [mul_pow, sq (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add (by norm_num),
                show m * (j : ℝ) + m * (j : ℝ) = 2 * m * (j : ℝ) by ring]
      calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (s - m) * (j : ℝ))) * ‖a j‖ₑ ^ 2 * ‖u j‖ₑ ^ 2
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * (s - m) * (j : ℝ))) *
              ((C : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * m * (j : ℝ)))) * ‖u j‖ₑ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le) zero_le
        _ = (C : ℝ≥0∞) ^ 2 *
              ((ENNReal.ofReal ((2 : ℝ) ^ (2 * (s - m) * (j : ℝ))) *
                ENNReal.ofReal ((2 : ℝ) ^ (2 * m * (j : ℝ)))) * ‖u j‖ₑ ^ 2) := by ring
        _ = (C : ℝ≥0∞) ^ 2 * (ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
              show 2 * (s - m) * (j : ℝ) + 2 * m * (j : ℝ) = 2 * s * (j : ℝ) by ring]
    rw [dyadicSeqScale_eSobolevNorm_apply, dyadicSeqScale_eSobolevNorm_apply]
    calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (s - m) * (j : ℝ))) *
            ‖dyadicMulOp a u j‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (∑' j : ℕ, (C : ℝ≥0∞) ^ 2 *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (tsum_le_tsum hterm) (by norm_num)
      _ = C * (∑' j : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) * ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            ENNReal.rpow_one]
  refine ⟨⟨C, hb⟩, fun u _ hq ↦ ?_⟩
  change dyadicSobolevGauge (s - m) (dyadicMulOp a u) = ⊤ at hq
  change dyadicSobolevGauge s u = ⊤
  by_contra hu; exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (hb u) hq

/-- Conjugate-linear diagonal formal adjoint on $\mathrm{End}_{\mathbb{C}}(\mathbb{N} \to
\mathbb{C})$ extracting the conjugated diagonal entries $j \mapsto \overline{(A e_j)_j}$. -/
noncomputable def dyadicDiagAdjoint :
    ((ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) →ₛₗ[starRingEnd ℂ] ((ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) where
  toFun A := dyadicMulOp (fun j ↦ starRingEnd ℂ (A (Pi.single j 1) j))
  map_add' _ _ := by ext u j; simp [add_mul]
  map_smul' _ _ := by ext u j; simp [mul_assoc]

/-- Coordinatewise evaluation of the diagonal formal adjoint `dyadicDiagAdjoint A`. -/
@[simp, grind =]
lemma dyadicDiagAdjoint_apply (A : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (u : ℕ → ℂ) (j : ℕ) :
    dyadicDiagAdjoint A u j = starRingEnd ℂ (A (Pi.single j 1) j) * u j := by rfl

/-- Definitional formula expressing `dyadicDiagAdjoint A` as a `dyadicMulOp`. -/
lemma dyadicDiagAdjoint_def (A : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) :
    dyadicDiagAdjoint A = dyadicMulOp (fun j ↦ starRingEnd ℂ (A (Pi.single j 1) j)) := by rfl

/-- Diagonal symbol extraction $j \mapsto \overline{(A e_j)_j} \in \Gamma^\mu(\mathbb{N})$
for $A \in \mathcal{L}^\mu$. -/
theorem dyadicDiagEntry_mem_symbolSubmodule {μ : ℝ} {A : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)}
    (hA : A ∈ dyadicSeqScale.boundedOpSubmodule μ) :
    (fun j ↦ starRingEnd ℂ (A (Pi.single j 1) j)) ∈ dyadicSymbolSubmodule μ := by
  rcases ((dyadicSeqScale.mem_boundedOpSubmodule_iff _ _).mp hA μ).1 with ⟨C, hb⟩
  refine ⟨C, fun k ↦ ?_⟩
  have hk := hb (Pi.single k 1); rw [sub_self] at hk
  have hrhs : dyadicSeqScale.eSobolevNorm μ (Pi.single k 1) =
      ENNReal.ofReal ((2 : ℝ) ^ (μ * (k : ℝ))) := by
    rw [dyadicSeqScale_eSobolevNorm_apply, tsum_eq_single k]
    · simp only [Pi.single_eq_same, eNorm_one, one_pow, mul_one]
      have hbase_nn : 0 ≤ (2 : ℝ) ^ (2 * μ * (k : ℝ)) := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (by norm_num),
        ← Real.rpow_mul (by norm_num), show 2 * μ * (k : ℝ) * (1 / 2 : ℝ) = μ * (k : ℝ) by ring]
    · intro j hjk; simp [Pi.single_eq_of_ne hjk]
  have hlhs : ‖A (Pi.single k 1) k‖ₑ ≤ dyadicSeqScale.eSobolevNorm 0 (A (Pi.single k 1)) := by
    have hle := le_tsum (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * (0 : ℝ) * (j : ℝ))) *
      ‖A (Pi.single k 1) j‖ₑ ^ 2) k
    have hk0 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (0 : ℝ) * (k : ℝ))) * ‖A (Pi.single k 1) k‖ₑ ^ 2 =
        ‖A (Pi.single k 1) k‖ₑ ^ 2 := by simp
    rw [hk0] at hle; rw [dyadicSeqScale_eSobolevNorm_apply]
    calc ‖A (Pi.single k 1) k‖ₑ = (‖A (Pi.single k 1) k‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
              show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (0 : ℝ) * (j : ℝ))) *
            ‖A (Pi.single k 1) j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
  rw [RCLike.eNorm_conj]; exact hlhs.trans (hrhs ▸ hk)

/-- Infinite-dimensional dyadic multiplier `ParadiffCalculus` on `ℕ → ℂ` over `dyadicSeqScale`
for any spatial regularity margin $\rho > 0$. -/
noncomputable def dyadicParadiffCalculus (ρ : ℝ) (hρ : 0 < ρ) :
    ParadiffCalculus ℕ (ℕ → ℂ) dyadicSeqScale ρ where
  symbolSubmodule := dyadicSymbolSubmodule
  quantize _ := dyadicMulOp
  formalAdjoint := dyadicDiagAdjoint
  essSupp _ := Set.univ
  ρ_pos := hρ
  one_mem_symbolSubmodule := ⟨1, fun _ ↦ by simp⟩
  symbolSubmodule_mono _ _ hm _ ha := by
    rcases ha with ⟨C, hC⟩
    refine ⟨C, fun j ↦ (hC j).trans (mul_le_mul_of_nonneg_left ?_ zero_le)⟩
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg j)))
  star_mem_symbolSubmodule _ _ ha := by
    rcases ha with ⟨C, hC⟩
    exact ⟨C, fun j ↦ by simpa only [Pi.star_apply, Complex.star_def, RCLike.eNorm_conj] using hC j⟩
  mul_mem_symbolSubmodule m₁ m₂ a b ha hb := by
    rcases ha with ⟨CA, hCA⟩; rcases hb with ⟨CB, hCB⟩
    refine ⟨CA * CB, fun j ↦ ?_⟩; rw [Pi.mul_apply, eNorm_mul]
    calc ‖a j‖ₑ * ‖b j‖ₑ
        ≤ (CA * ENNReal.ofReal ((2 : ℝ) ^ (m₁ * (j : ℝ)))) *
            (CB * ENNReal.ofReal ((2 : ℝ) ^ (m₂ * (j : ℝ)))) := mul_le_mul' (hCA j) (hCB j)
      _ = ↑(CA * CB) * (ENNReal.ofReal ((2 : ℝ) ^ (m₁ * (j : ℝ))) *
            ENNReal.ofReal ((2 : ℝ) ^ (m₂ * (j : ℝ)))) := by rw [ENNReal.coe_mul]; ring
      _ = ↑(CA * CB) * ENNReal.ofReal ((2 : ℝ) ^ ((m₁ + m₂) * (j : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
            show m₁ * (j : ℝ) + m₂ * (j : ℝ) = (m₁ + m₂) * (j : ℝ) by ring]
  quantize_mem_boundedOpSubmodule _ _ ha := dyadicMulOp_mem_boundedOpSubmodule ha
  quantize_order_change_mem m _ _ _ _ := by
    rw [sub_self]; exact (dyadicSeqScale.boundedOpSubmodule (m - min 1 ρ)).zero_mem
  quantize_one_sub_id_mem := by
    have heq : dyadicMulOp 1 - LinearMap.id = 0 := by ext u j; simp
    rw [heq]; exact (dyadicSeqScale.boundedOpSubmodule (-min 1 ρ)).zero_mem
  comp_quantize_sub_mem m₁ m₂ a b _ _ := by
    have heq : (dyadicMulOp a).comp (dyadicMulOp b) - dyadicMulOp (a * b) = 0 := by
      ext u j; simp [mul_assoc]
    rw [heq]; exact (dyadicSeqScale.boundedOpSubmodule (m₁ + m₂ - min 1 ρ)).zero_mem
  formalAdjoint_mem_boundedOpSubmodule _ _ hA :=
    dyadicMulOp_mem_boundedOpSubmodule (dyadicDiagEntry_mem_symbolSubmodule hA)
  formalAdjoint_involutive_quantize _ _ _ := by ext u j; simp
  formalAdjoint_comp_quantize _ _ _ _ _ _ := by ext u j; simp; ring
  formalAdjoint_quantize_sub_mem m a _ := by
    have heq : dyadicDiagAdjoint (dyadicMulOp a) - dyadicMulOp (star a) = 0 := by
      ext u j; simp [RCLike.star_def]
    rw [heq]; exact (dyadicSeqScale.boundedOpSubmodule (m - min 1 ρ)).zero_mem
  support_subset_essSupp _ _ _ := trivial
  essSupp_mul_subset _ _ _ _ := ⟨trivial, trivial⟩
  wavefrontSet_quantize_subset _ _ ha s u :=
    Set.subset_inter (((dyadicSeqScale.mem_boundedOpSubmodule_iff _ _).mp
      (dyadicMulOp_mem_boundedOpSubmodule ha) s).2 u) (Set.subset_univ _)

/-- Coordinatewise evaluation of quantization in `dyadicParadiffCalculus`. -/
@[simp, grind =]
lemma dyadicParadiffCalculus_quantize_apply (ρ : ℝ) (hρ : 0 < ρ) (m : ℝ) (a u : ℕ → ℂ) (j : ℕ) :
    (dyadicParadiffCalculus ρ hρ).quantize m a u j = a j * u j := by rfl

/-- Definitional identification of the symbol submodules and quantization maps of
`dyadicParadiffCalculus`. -/
lemma dyadicParadiffCalculus_def (ρ : ℝ) (hρ : 0 < ρ) :
    (dyadicParadiffCalculus ρ hρ).symbolSubmodule = dyadicSymbolSubmodule ∧
      (dyadicParadiffCalculus ρ hρ).quantize = fun _ ↦ dyadicMulOp := by exact ⟨rfl, rfl⟩

/-- Poisson-bracket refinement instance on `dyadicParadiffCalculus` for $\rho > 1$ with vanishing
bracket (since multiplier operators on `ℕ → ℂ` commute identically). -/
theorem hasParadiffPoissonBracket_dyadic (ρ : ℝ) (hρ : 1 < ρ) :
    HasParadiffPoissonBracket (dyadicParadiffCalculus ρ (zero_lt_one.trans hρ)) 0 (fun _ ↦ 0) where
  one_lt_ρ := hρ
  bracket_swap _ _ := by simp
  subQuantize_bracket_mem m₁ m₂ _ _ _ _ := by
    simp only [LinearMap.zero_apply]
    exact (dyadicSeqScale.boundedOpSubmodule (m₁ + m₂ - 1)).zero_mem
  comm_sub_subQuantize_mem m₁ m₂ a b _ _ := by
    have hcomm : ((dyadicParadiffCalculus ρ (zero_lt_one.trans hρ)).quantize m₁ a).comp
        ((dyadicParadiffCalculus ρ (zero_lt_one.trans hρ)).quantize m₂ b) -
        ((dyadicParadiffCalculus ρ (zero_lt_one.trans hρ)).quantize m₂ b).comp
        ((dyadicParadiffCalculus ρ (zero_lt_one.trans hρ)).quantize m₁ a) = 0 := by
      ext u j; simp; ring
    rw [hcomm]; simp only [smul_zero, LinearMap.zero_apply, sub_zero]
    exact (dyadicSeqScale.boundedOpSubmodule (m₁ + m₂ - min 2 ρ)).zero_mem

/-- Canonical elliptic dyadic symbol $p_j = 2^{m j}$ of order $m \in \mathbb{R}$. -/
noncomputable def dyadicEllipticSymbol (m : ℝ) : ℕ → ℂ :=
  fun j ↦ (((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ)

/-- Coordinatewise evaluation `dyadicEllipticSymbol m j = 2^{m j}`. -/
@[simp, grind =]
lemma dyadicEllipticSymbol_apply (m : ℝ) (j : ℕ) :
    dyadicEllipticSymbol m j = (((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ) := by rfl

/-- Functional definition of `dyadicEllipticSymbol m`. -/
lemma dyadicEllipticSymbol_def (m : ℝ) :
    dyadicEllipticSymbol m = fun j : ℕ ↦ (((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ) := by rfl

/-- Membership $p \in \Gamma^m(\mathbb{N})$ of `dyadicEllipticSymbol m`. -/
theorem dyadicEllipticSymbol_mem (m : ℝ) : dyadicEllipticSymbol m ∈ dyadicSymbolSubmodule m :=
  ⟨1, fun j ↦ by
    rw [dyadicEllipticSymbol_apply, ENNReal.coe_one, one_mul, ← Complex.coe_algebraMap,
      eNorm_algebraMap', Real.eNorm_of_nonneg (by positivity)]⟩

/-- Pointwise inversion identity `dyadicEllipticSymbol (-m) * dyadicEllipticSymbol m = 1`. -/
theorem dyadicEllipticSymbol_neg_mul (m : ℝ) :
    dyadicEllipticSymbol (-m) * dyadicEllipticSymbol m = 1 := by
  ext j
  rw [Pi.mul_apply, Pi.one_apply, dyadicEllipticSymbol_apply, dyadicEllipticSymbol_apply,
    ← Complex.ofReal_mul, ← Real.rpow_add (by norm_num),
    show -m * (j : ℝ) + m * (j : ℝ) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]

/-- Rank-one rough Bony paralinearization remainder $E_\rho : (\mathbb{N} \to \mathbb{C})
\to_{\mathbb{C}} (\mathbb{N} \to \mathbb{C})$ defined by $(E_\rho u)_0 = -u_0$ and
$(E_\rho u)_j = -(j + 1)^{-1} 2^{-\rho j} u_0$ for $j \ge 1$. -/
noncomputable def dyadicRoughRemainder (ρ : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun u j :=
    if j = 0 then -u 0
    else -((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(ρ * (j : ℝ))) : ℝ) : ℂ) * u 0
  map_add' _ _ := by
    ext j; by_cases hj : j = 0
    · simp [hj, add_comm]
    · simp [hj, mul_add]
  map_smul' _ _ := by ext j; by_cases hj : j = 0 <;> simp [hj, mul_left_comm]

/-- Zeroth coordinate $(E_\rho u)_0 = -u_0$ of `dyadicRoughRemainder ρ`. -/
@[simp, grind =]
lemma dyadicRoughRemainder_apply_zero (ρ : ℝ) (u : ℕ → ℂ) :
    dyadicRoughRemainder ρ u 0 = -u 0 := by rfl

/-- Nonzero coordinate evaluation $(E_\rho u)_j = -(j + 1)^{-1} 2^{-\rho j} u_0$ for $j \ne 0$. -/
lemma dyadicRoughRemainder_apply_of_ne_zero (ρ : ℝ) (u : ℕ → ℂ) {j : ℕ} (hj : j ≠ 0) :
    dyadicRoughRemainder ρ u j =
      -((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(ρ * (j : ℝ))) : ℝ) : ℂ) * u 0 := by
  change (if j = 0 then _ else _) = _; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

/-- Explicit piecewise formula for `dyadicRoughRemainder ρ u j`. -/
lemma dyadicRoughRemainder_def (ρ : ℝ) (u : ℕ → ℂ) (j : ℕ) :
    dyadicRoughRemainder ρ u j =
      if j = 0 then -u 0
      else -((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(ρ * (j : ℝ))) : ℝ) : ℂ) * u 0 := by rfl

private lemma summable_dyadicRoughProfile :
    Summable (fun j : ℕ ↦ (if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) := by
  have hbase : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have htail : Summable (fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹) ^ 2) :=
    hbase.congr fun j ↦ by push_cast; rw [one_div, inv_pow]
  refine htail.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
  by_cases hj : j = 0
  · subst hj; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

private lemma dyadicProfile_enorm_sq (α β : ℝ) (j : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (2 * α * (j : ℝ))) *
      ‖((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(β * (j : ℝ))) : ℝ) : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (α - β) * (j : ℝ))) *
        ENNReal.ofReal ((((j : ℝ) + 1)⁻¹) ^ 2) := by
  have hnn : 0 ≤ ((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(β * (j : ℝ))) := by positivity
  have hpow : (2 : ℝ) ^ (2 * α * (j : ℝ)) *
      ((2 : ℝ) ^ (-(β * (j : ℝ))) * (2 : ℝ) ^ (-(β * (j : ℝ)))) =
      (2 : ℝ) ^ (2 * (α - β) * (j : ℝ)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [← Complex.coe_algebraMap, eNorm_algebraMap', Real.eNorm_of_nonneg hnn, sq (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul hnn, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc (2 : ℝ) ^ (2 * α * (j : ℝ)) *
        ((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(β * (j : ℝ)))) *
          (((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(β * (j : ℝ)))))
      = ((2 : ℝ) ^ (2 * α * (j : ℝ)) *
          ((2 : ℝ) ^ (-(β * (j : ℝ))) * (2 : ℝ) ^ (-(β * (j : ℝ))))) *
          (((j : ℝ) + 1)⁻¹) ^ 2 := by ring
    _ = (2 : ℝ) ^ (2 * (α - β) * (j : ℝ)) * (((j : ℝ) + 1)⁻¹) ^ 2 := by rw [hpow]

/-- Boundedness of the rough paralinearization remainder $E_\rho$ on $H^0(\mathbb{C}^{\mathbb{N}})$
into $H^\rho(\mathbb{C}^{\mathbb{N}})$: there exists $C \in \mathbb{R}_{\ge 0}$ such that
$\|E_\rho u\|_{H^\rho} \le C \|u\|_{H^0}$ for all $u \in \mathbb{C}^{\mathbb{N}}$. -/
theorem dyadicRoughRemainder_eSobolevNorm_le (ρ : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℕ → ℂ,
      dyadicSeqScale.eSobolevNorm ρ (dyadicRoughRemainder ρ u) ≤
        C * dyadicSeqScale.eSobolevNorm 0 u := by
  let S₀ : ℝ≥0∞ :=
    (∑' j : ℕ, ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2)) ^ (1 / 2 : ℝ)
  have hS₀_ne_top : S₀ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) summable_dyadicRoughProfile.tsum_ofReal_ne_top
  refine ⟨S₀.toNNReal, fun u ↦ ?_⟩; rw [ENNReal.coe_toNNReal hS₀_ne_top]
  have hterm (j : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * ρ * (j : ℝ))) * ‖dyadicRoughRemainder ρ u j‖ₑ ^ 2 =
        ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) * ‖u 0‖ₑ ^ 2 := by
    by_cases hj : j = 0
    · subst hj; simp
    · rw [dyadicRoughRemainder_apply_of_ne_zero ρ u hj,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), neg_mul, eNorm_neg, eNorm_mul, mul_pow,
        ← mul_assoc, dyadicProfile_enorm_sq ρ ρ j, sub_self, mul_zero, zero_mul, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
  calc dyadicSeqScale.eSobolevNorm ρ (dyadicRoughRemainder ρ u)
      = (∑' j : ℕ, ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) *
          ‖u 0‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [dyadicSeqScale_eSobolevNorm_apply]; simp_rw [hterm]
    _ = S₀ * ‖u 0‖ₑ := by
        rw [ENNReal.tsum_mul_right, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ S₀ * dyadicSeqScale.eSobolevNorm 0 u :=
        mul_le_mul_of_nonneg_left (enorm_zero_le_dyadicSeqScale 0 u) zero_le

/-- Explicit nonzero ceiling solution $u \in \mathbb{C}^{\mathbb{N}}$ defined by $u_0 = 1$ and
$u_j = (j + 1)^{-1} 2^{-(\rho + m) j}$ for $j \ge 1$. -/
noncomputable def dyadicCeilingSolution (ρ m : ℝ) : ℕ → ℂ := fun j ↦
  if j = 0 then 1 else ((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ))) : ℝ) : ℂ)

/-- Zeroth coordinate $u_0 = 1$ of `dyadicCeilingSolution ρ m`. -/
@[simp, grind =]
lemma dyadicCeilingSolution_apply_zero (ρ m : ℝ) : dyadicCeilingSolution ρ m 0 = 1 := by rfl

/-- Nonzero coordinate evaluation $u_j = (j + 1)^{-1} 2^{-(\rho + m) j}$ of
`dyadicCeilingSolution ρ m` for $j \ne 0$. -/
lemma dyadicCeilingSolution_apply_of_ne_zero (ρ m : ℝ) {j : ℕ} (hj : j ≠ 0) :
    dyadicCeilingSolution ρ m j =
      ((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ))) : ℝ) : ℂ) := by
  change (if j = 0 then _ else _) = _; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

/-- Explicit piecewise formula for `dyadicCeilingSolution ρ m`. -/
lemma dyadicCeilingSolution_def (ρ m : ℝ) :
    dyadicCeilingSolution ρ m = fun j : ℕ ↦
      if j = 0 then 1
      else ((((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ))) : ℝ) : ℂ) := by rfl

/-- Non-vanishing `dyadicCeilingSolution ρ m ≠ 0` of the paralinearization ceiling witness. -/
theorem dyadicCeilingSolution_ne_zero (ρ m : ℝ) : dyadicCeilingSolution ρ m ≠ 0 := by
  intro h; have h0 : dyadicCeilingSolution ρ m 0 = 0 := congr_fun h 0; simp at h0

/-- Exact homogeneous rough-paralinearized elliptic equation
$T^{(m)}(p) u + E_\rho u = 0$ satisfied by `dyadicCeilingSolution ρ m`. -/
theorem dyadicCeilingSolution_equation (ρ : ℝ) (hρ : 0 < ρ) (m : ℝ) :
    (dyadicParadiffCalculus ρ hρ).quantize m (dyadicEllipticSymbol m) (dyadicCeilingSolution ρ m) +
      dyadicRoughRemainder ρ (dyadicCeilingSolution ρ m) = 0 := by
  ext j
  rw [Pi.add_apply, Pi.zero_apply, dyadicParadiffCalculus_quantize_apply,
    dyadicEllipticSymbol_apply]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [dyadicCeilingSolution_apply_of_ne_zero ρ m hj,
      dyadicRoughRemainder_apply_of_ne_zero ρ _ hj, dyadicCeilingSolution_apply_zero, mul_one,
      ← Complex.ofReal_mul]
    have hpow : (2 : ℝ) ^ (m * (j : ℝ)) *
        (((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ)))) =
        ((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(ρ * (j : ℝ))) := by
      calc (2 : ℝ) ^ (m * (j : ℝ)) * (((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ))))
          = ((j : ℝ) + 1)⁻¹ *
              ((2 : ℝ) ^ (m * (j : ℝ)) * (2 : ℝ) ^ (-((ρ + m) * (j : ℝ)))) := by ring
        _ = ((j : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(ρ * (j : ℝ))) := by
            rw [← Real.rpow_add (by norm_num),
              show m * (j : ℝ) + -((ρ + m) * (j : ℝ)) = -(ρ * (j : ℝ)) by ring]
    rw [hpow, add_neg_cancel]

/-- Sharp ceiling membership: `dyadicCeilingSolution ρ m` belongs to
$H^{\rho + m}(\mathbb{C}^{\mathbb{N}})$. -/
theorem dyadicCeilingSolution_mem_ceiling (ρ m : ℝ) :
    dyadicSeqScale.MemExtendedSobolev (ρ + m) (dyadicCeilingSolution ρ m) := by
  rw [ExtendedSobolevScale.memExtendedSobolev_iff, dyadicSeqScale_eSobolevNorm_apply]
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
  have hterm (j : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (ρ + m) * (j : ℝ))) *
        ‖dyadicCeilingSolution ρ m j‖ₑ ^ 2 =
        ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) := by
    by_cases hj : j = 0
    · subst hj; simp
    · rw [dyadicCeilingSolution_apply_of_ne_zero ρ m hj,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), dyadicProfile_enorm_sq (ρ + m) (ρ + m) j,
        sub_self, mul_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp_rw [hterm]; exact summable_dyadicRoughProfile.tsum_ofReal_ne_top

/-- Base $H^0$ membership: when $\rho + m \ge 0$, `dyadicCeilingSolution ρ m` belongs to
$H^0(\mathbb{C}^{\mathbb{N}})$. -/
theorem dyadicCeilingSolution_mem_zero {ρ m : ℝ} (hρm : 0 ≤ ρ + m) :
    dyadicSeqScale.MemExtendedSobolev 0 (dyadicCeilingSolution ρ m) :=
  dyadicSeqScale.memExtendedSobolev_mono hρm (dyadicCeilingSolution_mem_ceiling ρ m)

/-- Divergence above the paralinearization ceiling: for every $\theta > \rho$,
$\|\mathrm{dyadicCeilingSolution}(\rho, m)\|_{H^{\theta + m}} = \infty$. -/
theorem dyadicCeilingSolution_eSobolevNorm_eq_top (ρ m : ℝ) {θ : ℝ} (hθ : ρ < θ) :
    dyadicSeqScale.eSobolevNorm (θ + m) (dyadicCeilingSolution ρ m) = ⊤ := by
  let δ : ℝ := θ - ρ
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hterm (j : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (θ + m) * (j : ℝ))) *
        ‖dyadicCeilingSolution ρ m j‖ₑ ^ 2 =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * δ * (j : ℝ))) *
          ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) := by
    by_cases hj : j = 0
    · subst hj; simp
    · have hsub : θ + m - (ρ + m) = δ := by dsimp only [δ]; ring
      rw [dyadicCeilingSolution_apply_of_ne_zero ρ m hj,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), dyadicProfile_enorm_sq (θ + m) (ρ + m) j,
        hsub]
  have htsum_top :
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * δ * (j : ℝ))) *
        ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2)) = ⊤ := by
    by_contra hne
    have h0 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne
    rw [Nat.cofinite_eq_atTop] at h0
    have hb : 0 < Real.log 2 * (2 * δ) := mul_pos (Real.log_pos (by norm_num)) (by positivity)
    have ht := (tendsto_exp_mul_div_rpow_atTop 2 (Real.log 2 * (2 * δ)) hb).comp
      tendsto_natCast_atTop_atTop
    have hev1 := ht.eventually (Filter.eventually_ge_atTop 4)
    have hev0 : ∀ᶠ j : ℕ in Filter.atTop,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * δ * (j : ℝ))) *
          ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) < 1 :=
      h0.eventually (Iio_mem_nhds zero_lt_one)
    rcases (hev1.and (hev0.and (Filter.eventually_ge_atTop 1))).exists with ⟨j, hj4, hjlt, hj1⟩
    have hj0 : j ≠ 0 := by omega
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    change 4 ≤ Real.exp (Real.log 2 * (2 * δ) * (j : ℝ)) / (j : ℝ) ^ (2 : ℝ) at hj4
    have hexp : Real.exp (Real.log 2 * (2 * δ) * (j : ℝ)) = (2 : ℝ) ^ (2 * δ * (j : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    rw [hexp, Real.rpow_two] at hj4
    have hj_add : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by
      have h1j : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1; nlinarith
    have hge1 : 1 ≤ (2 : ℝ) ^ (2 * δ * (j : ℝ)) * (((j : ℝ) + 1)⁻¹) ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      linarith [(le_div_iff₀ (sq_pos_of_pos hjpos)).mp hj4]
    have hge_enn : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * δ * (j : ℝ))) *
          ENNReal.ofReal ((if j = 0 then (1 : ℝ) else ((j : ℝ) + 1)⁻¹) ^ 2) := by
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj0 h), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.one_le_ofReal.mpr hge1
    exact not_lt_of_ge hge_enn hjlt
  rw [dyadicSeqScale_eSobolevNorm_apply]; simp_rw [hterm]
  rw [htsum_top, ENNReal.top_rpow_of_pos (by norm_num)]

/-- Non-membership above the paralinearization ceiling: for every $\theta > \rho$,
`dyadicCeilingSolution ρ m` does not belong to $H^{\theta + m}(\mathbb{C}^{\mathbb{N}})$. -/
theorem dyadicCeilingSolution_not_mem_above (ρ m : ℝ) {θ : ℝ} (hθ : ρ < θ) :
    ¬ dyadicSeqScale.MemExtendedSobolev (θ + m) (dyadicCeilingSolution ρ m) := by
  rw [ExtendedSobolevScale.memExtendedSobolev_iff, dyadicCeilingSolution_eSobolevNorm_eq_top ρ m hθ]
  exact not_not.mpr rfl

/-- Packaged paralinearization ceiling theorem on the infinite-dimensional dyadic sequence scale:
for every $\rho > 0$ and $m \in \mathbb{R}$ with $\rho + m \ge 0$, there exists a rough
paralinearization remainder $E_\rho : (\mathbb{N} \to \mathbb{C}) \to_{\mathbb{C}} (\mathbb{N} \to
\mathbb{C})$ bounded from $H^0$ to $H^\rho$ and a nonzero solution $u \in H^0$ of
$T^{(m)}(p) u + E_\rho u = 0$ belonging to $H^{\rho + m}$ yet satisfying
$\|u\|_{H^{\theta + m}} = \infty$ for every $\theta > \rho$. -/
theorem exists_dyadic_paralinearization_ceiling {ρ m : ℝ} (hρ : 0 < ρ) (hρm : 0 ≤ ρ + m) :
    ∃ (E : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (u : ℕ → ℂ),
      (∃ C : ℝ≥0, ∀ v : ℕ → ℂ,
        dyadicSeqScale.eSobolevNorm ρ (E v) ≤ C * dyadicSeqScale.eSobolevNorm 0 v) ∧
      u ≠ 0 ∧
      (dyadicParadiffCalculus ρ hρ).quantize m (dyadicEllipticSymbol m) u + E u = 0 ∧
      dyadicSeqScale.MemExtendedSobolev 0 u ∧
      dyadicSeqScale.MemExtendedSobolev (ρ + m) u ∧
      ∀ θ : ℝ, ρ < θ → dyadicSeqScale.eSobolevNorm (θ + m) u = ⊤ :=
  ⟨dyadicRoughRemainder ρ, dyadicCeilingSolution ρ m, dyadicRoughRemainder_eSobolevNorm_le ρ,
    dyadicCeilingSolution_ne_zero ρ m, dyadicCeilingSolution_equation ρ hρ m,
    dyadicCeilingSolution_mem_zero hρm, dyadicCeilingSolution_mem_ceiling ρ m,
    fun _ hθ ↦ dyadicCeilingSolution_eSobolevNorm_eq_top ρ m hθ⟩

/-- Negative non-tautology witness for `IsLeftParametrixMod`: on `dyadicSeqScale`, the zero
operator admits no left parametrix modulo $-\sigma$ for any $\sigma > 0$. -/
theorem not_isLeftParametrixMod_zero_dyadicSeqScale (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (Q : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) : ¬ IsLeftParametrixMod dyadicSeqScale m σ 0 Q := by
  intro hPQ
  have hu0 := dyadicCeilingSolution_mem_zero (ρ := σ) (m := 0) (by linarith)
  have hP0 : dyadicSeqScale.MemExtendedSobolev (0 + 2 * σ - m)
      ((0 : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) (dyadicCeilingSolution σ 0)) := by
    simp
  have hboot := hPQ.memExtendedSobolev_of_bootstrap hσ (s := 0) (t := 2 * σ) (by positivity)
    hP0 hu0
  rw [zero_add] at hboot
  exact dyadicCeilingSolution_not_mem_above σ 0 (θ := 2 * σ) (by linarith)
    (by simpa only [add_zero] using hboot)

/-- Negative non-tautology witness for `HasParadiffPoissonBracket`: no `ParadiffCalculus` of
sub-unit regularity margin $\rho \le 1$ admits a Poisson-bracket commutator refinement. -/
theorem not_hasParadiffPoissonBracket_of_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (bracket : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ))
    (subQuantize : ℝ → (ℕ → ℂ) →ₗ[ℂ] ((ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ))) :
    ¬ HasParadiffPoissonBracket (dyadicParadiffCalculus ρ hρ) bracket subQuantize := by
  intro hPB
  have h1 : 1 < ρ := HasParadiffPoissonBracket.one_lt_ρ (C := dyadicParadiffCalculus ρ hρ)
    (bracket := bracket) (subQuantize := subQuantize)
  linarith

/-- Negative non-tautology witness for `IsRightParametrixMod`: on `dyadicSeqScale`, the zero
operator admits no right parametrix modulo $-\sigma$ for any $\sigma > 0$. -/
theorem not_isRightParametrixMod_zero_dyadicSeqScale (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (Q : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) : ¬ IsRightParametrixMod dyadicSeqScale m σ 0 Q := by
  rw [isRightParametrixMod_iff]; rintro ⟨_, _, hrem⟩
  have hneg : LinearMap.id ∈ dyadicSeqScale.boundedOpSubmodule (-σ) := by
    simpa only [LinearMap.zero_comp, zero_sub, neg_neg] using
      (dyadicSeqScale.boundedOpSubmodule (-σ)).neg_mem hrem
  have hu0 := dyadicCeilingSolution_mem_zero (ρ := σ) (m := 0) (by linarith)
  have hgain := dyadicSeqScale.memExtendedSobolev_of_boundedOp hneg hu0
  rw [zero_sub, neg_neg] at hgain
  exact dyadicCeilingSolution_not_mem_above σ 0 (θ := 2 * σ) (by linarith)
    (by
      have h2 := dyadicSeqScale.memExtendedSobolev_of_boundedOp hneg hgain
      simpa only [sub_neg_eq_add, add_zero, two_mul, LinearMap.id_apply] using h2)

end DyadicRealization

end Microlocal
