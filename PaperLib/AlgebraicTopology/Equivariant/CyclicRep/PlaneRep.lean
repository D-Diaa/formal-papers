module

public import PaperLib.RepresentationTheory.RepresentationRing.CharacterPairing

import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Real Cyclic Representations, Character Identities, and Fixed-Point Parity in $RO(C_N)$

This module constructs genuine finite-dimensional real representations of cyclic groups
$C_N = \mathrm{Multiplicative}(\mathbb{Z}/N\mathbb{Z})$ in `FDRep ℝ (Multiplicative (ZMod N))`
together with their classes in the real representation ring
$RO(C_N) = \mathrm{TauCeti.repRing}\ \mathbb{R}\ (\mathrm{Multiplicative}(\mathrm{ZMod}\ N))$,
proves periodicity, reflection symmetry, and the odd-order and prime-power regular-representation
decompositions in $RO(C_N)$, and establishes integer subgroup fixed-point dimension homomorphisms
and the odd-prime fixed-point parity theorem on $RO(C_{p^k})$.

## Main declarations

- **Real cyclic representations**: `AlgebraicTopology.planeRotation`,
  `AlgebraicTopology.cyclicTrivRep`, `AlgebraicTopology.cyclicPlaneRepresentation`,
  `AlgebraicTopology.cyclicPlaneRep`, `AlgebraicTopology.cyclicRegRepresentation`,
  `AlgebraicTopology.cyclicRegRep`, and their character formulas.
- **Identities in $RO(C_N)$**: `AlgebraicTopology.of_cyclicTrivRep_eq_one`,
  `AlgebraicTopology.of_cyclicPlaneRep_zero`, `AlgebraicTopology.of_cyclicPlaneRep_add_period`,
  `AlgebraicTopology.of_cyclicPlaneRep_sub`,
  `AlgebraicTopology.sum_Icc_of_cyclicPlaneRep_eq_two_smul_regRep`,
  `AlgebraicTopology.of_cyclicRegRep_eq_triv_add_sum_planeRep_of_odd`, and
  `AlgebraicTopology.of_cyclicRegRep_prime_pow`.
- **Subgroup inclusions and fixed-point dimensions on $RO(C_{p^k})$**:
  `AlgebraicTopology.cyclicSubgroupHom`, `AlgebraicTopology.cyclicSubgroupHom_injective`,
  `AlgebraicTopology.repRingFixedDim`, `AlgebraicTopology.repRingFixedDim_of`,
  `AlgebraicTopology.repRingFixedDim_cyclicPlaneRep`,
  `AlgebraicTopology.repRingFixedDim_cyclicRegRep`, and the odd-prime parity theorem
  `AlgebraicTopology.two_dvd_repRingFixedDim_sub_succ`.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace AlgebraicTopology

/-! ### 1. Real Representations of Cyclic Groups -/

section CyclicReps

/-- Planar rotation by angle `θ` on `Fin 2 → ℝ`. -/
noncomputable def planeRotation (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v i := match i with
    | 0 => Real.cos θ * v 0 - Real.sin θ * v 1
    | 1 => Real.sin θ * v 0 + Real.cos θ * v 1
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring

@[simp, grind =] lemma planeRotation_apply_zero (θ : ℝ) (v : Fin 2 → ℝ) :
    planeRotation θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl

@[simp, grind =] lemma planeRotation_apply_one (θ : ℝ) (v : Fin 2 → ℝ) :
    planeRotation θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl

@[simp] lemma planeRotation_zero : planeRotation 0 = LinearMap.id := by
  ext v i; fin_cases i <;> simp

/-- Composition of planar rotations adds rotation angles. -/
theorem planeRotation_add (θ₁ θ₂ : ℝ) :
    planeRotation (θ₁ + θ₂) = planeRotation θ₁ ∘ₗ planeRotation θ₂ := by
  refine LinearMap.ext fun v ↦ funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [LinearMap.comp_apply, planeRotation_apply_zero, planeRotation_apply_one,
      Real.cos_add, Real.sin_add]
    ring
  · simp only [LinearMap.comp_apply, planeRotation_apply_zero, planeRotation_apply_one,
      Real.cos_add, Real.sin_add]
    ring

/-- Planar rotation is $2\pi$-periodic with respect to natural-number multiples of $2\pi$. -/
theorem planeRotation_add_nat_mul_two_pi (θ : ℝ) (n : ℕ) :
    planeRotation (θ + (n : ℝ) * (2 * Real.pi)) = planeRotation θ := by
  refine LinearMap.ext fun v ↦ funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [planeRotation_apply_zero, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · simp only [planeRotation_apply_one, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

@[simp] lemma trace_planeRotation (θ : ℝ) :
    LinearMap.trace ℝ (Fin 2 → ℝ) (planeRotation θ) = 2 * Real.cos θ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)), Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    planeRotation_apply_zero, planeRotation_apply_one, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- The one-dimensional trivial real representation of `C_N = Multiplicative (ZMod N)`. -/
noncomputable def cyclicTrivRep (N : ℕ) : FDRep ℝ (Multiplicative (ZMod N)) :=
  FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod N)) ℝ)

lemma cyclicTrivRep_def (N : ℕ) :
    cyclicTrivRep N = FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod N)) ℝ) := rfl

@[simp, grind =] theorem cyclicTrivRep_character (N : ℕ) (g : Multiplicative (ZMod N)) :
    (cyclicTrivRep N).character g = 1 := by
  change LinearMap.trace ℝ ℝ LinearMap.id = 1; simp

/-- Virtual character of `[cyclicTrivRep N]` in `RO(C_N)` evaluates to `1` everywhere. -/
theorem repRingCharacter_cyclicTrivRep (N : ℕ) (g : Multiplicative (ZMod N)) :
    repRingCharacter ℝ (Multiplicative (ZMod N)) (SplitK0.of (cyclicTrivRep N)) g = 1 := by
  rw [repRingCharacter_of, cyclicTrivRep_character]

/-- In `TauCeti.repRing ℝ (Multiplicative (ZMod N))`, `[cyclicTrivRep N]` equals `1`. -/
@[simp] theorem of_cyclicTrivRep_eq_one (N : ℕ) :
    SplitK0.of (cyclicTrivRep N) = (1 : repRing ℝ (Multiplicative (ZMod N))) := by
  rw [SplitK0.one_def]
  exact SplitK0.of_congr (Action.mkIso (Iso.refl _) fun _ ↦ rfl)

/-- Unbundled 2D real rotation representation of `Multiplicative (ZMod N)` of winding number `j`,
acting on `Fin 2 → ℝ` by rotation through angle `2 * Real.pi * j * x.val / N`. -/
noncomputable def cyclicPlaneRepresentation (N j : ℕ) :
    Representation ℝ (Multiplicative (ZMod N)) (Fin 2 → ℝ) where
  toFun g := planeRotation (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ))
  map_one' := by
    simp only [toAdd_one, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
      planeRotation_zero]
    rfl
  map_mul' g₁ g₂ := by
    change planeRotation (2 * Real.pi * (j : ℝ) *
        (((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ : ZMod N).val : ℝ)) / (N : ℝ)) =
      planeRotation (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g₁).val : ℝ) / (N : ℝ)) ∘ₗ
        planeRotation (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g₂).val : ℝ) / (N : ℝ))
    rw [← planeRotation_add]
    set x := Multiplicative.toAdd g₁; set y := Multiplicative.toAdd g₂
    by_cases hN : N = 0
    · subst hN; simp
    · have : NeZero N := ⟨hN⟩
      have hN_r : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hcast : ((x + y).val : ℝ) + (N : ℝ) * (((x.val + y.val) / N : ℕ) : ℝ) =
          (x.val : ℝ) + (y.val : ℝ) := by
        exact_mod_cast (by rw [ZMod.val_add, Nat.mod_add_div] :
          (x + y).val + N * ((x.val + y.val) / N) = x.val + y.val)
      have hang : 2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ) +
            2 * Real.pi * (j : ℝ) * (y.val : ℝ) / (N : ℝ) =
          2 * Real.pi * (j : ℝ) * ((x + y).val : ℝ) / (N : ℝ) +
            ((j * ((x.val + y.val) / N) : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast
        rw [show 2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ) +
            2 * Real.pi * (j : ℝ) * (y.val : ℝ) / (N : ℝ) =
          2 * Real.pi * (j : ℝ) * ((x.val : ℝ) + (y.val : ℝ)) / (N : ℝ) by ring, ← hcast]
        field_simp [hN_r]
      rw [hang, planeRotation_add_nat_mul_two_pi]

@[simp, grind =] lemma cyclicPlaneRepresentation_apply (N j : ℕ) (x : ZMod N) :
    cyclicPlaneRepresentation N j (Multiplicative.ofAdd x) =
      planeRotation (2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ)) := rfl

/-- Genuine 2D real rotation representation $\lambda(j)$ of
$C_N = \mathrm{Multiplicative}(\mathbb{Z}/N\mathbb{Z})$. -/
noncomputable def cyclicPlaneRep (N j : ℕ) : FDRep ℝ (Multiplicative (ZMod N)) :=
  FDRep.of (cyclicPlaneRepresentation N j)

lemma cyclicPlaneRep_def (N j : ℕ) :
    cyclicPlaneRep N j = FDRep.of (cyclicPlaneRepresentation N j) := rfl

@[simp, grind =] theorem cyclicPlaneRep_character (N j : ℕ) (x : ZMod N) :
    (cyclicPlaneRep N j).character (Multiplicative.ofAdd x) =
      2 * Real.cos (2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ)) :=
  trace_planeRotation _

@[simp] theorem repRingCharacter_cyclicPlaneRep (N j : ℕ) (x : ZMod N) :
    repRingCharacter ℝ (Multiplicative (ZMod N)) (SplitK0.of (cyclicPlaneRep N j))
        (Multiplicative.ofAdd x) =
      2 * Real.cos (2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ)) := by
  rw [repRingCharacter_of, cyclicPlaneRep_character]

/-- Unbundled left-regular real representation of `Multiplicative (ZMod N)` on `ZMod N → ℝ`. -/
noncomputable def cyclicRegRepresentation (N : ℕ) :
    Representation ℝ (Multiplicative (ZMod N)) (ZMod N → ℝ) where
  toFun g :=
    { toFun := fun f y ↦ f (y - Multiplicative.toAdd g)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f y; simp
  map_mul' g₁ g₂ := by
    ext f y
    change f (y - (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) =
      f (y - Multiplicative.toAdd g₁ - Multiplicative.toAdd g₂)
    rw [sub_add_eq_sub_sub]

@[simp, grind =] lemma cyclicRegRepresentation_apply (N : ℕ) (g : Multiplicative (ZMod N))
    (f : ZMod N → ℝ) (y : ZMod N) :
    cyclicRegRepresentation N g f y = f (y - Multiplicative.toAdd g) := rfl

/-- Left-regular real representation $\rho_N$ of
$C_N = \mathrm{Multiplicative}(\mathbb{Z}/N\mathbb{Z})$ on
$\mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def cyclicRegRep (N : ℕ) [NeZero N] : FDRep ℝ (Multiplicative (ZMod N)) :=
  FDRep.of (cyclicRegRepresentation N)

lemma cyclicRegRep_def (N : ℕ) [NeZero N] :
    cyclicRegRep N = FDRep.of (cyclicRegRepresentation N) := rfl

@[simp, grind =] theorem cyclicRegRep_character (N : ℕ) [NeZero N]
    (g : Multiplicative (ZMod N)) :
    (cyclicRegRep N).character g = if g = 1 then (N : ℝ) else 0 := by
  change LinearMap.trace ℝ (ZMod N → ℝ) (cyclicRegRepresentation N g) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (ZMod N)), Matrix.trace]
  have hdiag (y : ZMod N) :
      LinearMap.toMatrix (Pi.basisFun ℝ (ZMod N)) (Pi.basisFun ℝ (ZMod N))
          (cyclicRegRepresentation N g) y y = if g = 1 then (1 : ℝ) else 0 := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      cyclicRegRepresentation_apply]
    by_cases hg : g = 1 <;> simp [hg]
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  split_ifs <;> simp

@[simp] theorem repRingCharacter_cyclicRegRep (N : ℕ) [NeZero N] (g : Multiplicative (ZMod N)) :
    repRingCharacter ℝ (Multiplicative (ZMod N)) (SplitK0.of (cyclicRegRep N)) g =
      if g = 1 then (N : ℝ) else 0 := by
  rw [repRingCharacter_of, cyclicRegRep_character]

end CyclicReps

/-! ### 2. Trigonometric Character Sums and Identities in $RO(C_N)$ -/

section RepRingIdentities

private lemma sum_cos_two_pi_div (N a : ℕ) [NeZero N] :
    ∑ j ∈ Finset.range N, Real.cos (2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ)) =
      if N ∣ a then (N : ℝ) else 0 := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set θ : ℝ := 2 * Real.pi * (a : ℝ) / (N : ℝ)
  set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hterm (j : ℕ) :
      Real.cos (2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ)) = (ζ ^ j).re := by
    rw [show 2 * Real.pi * (j : ℝ) * (a : ℝ) / (N : ℝ) = (j : ℝ) * θ by simp [θ]; ring,
      ← Complex.exp_ofReal_mul_I_re]
    congr 1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.re_sum]
  by_cases hdvd : N ∣ a
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ : ζ = 1 := Complex.exp_eq_one_iff.mpr ⟨(m : ℤ), by
      simp only [θ, Int.cast_natCast, Nat.cast_mul]; push_cast; field_simp [hN_c]⟩
    simp [hζ]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hθ : (θ : ℂ) * Complex.I =
          ((a : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [θ]; push_cast; ring
      have hint : (a : ℤ) = m * (N : ℤ) := by
        exact_mod_cast (div_eq_iff hN_c).mp (mul_right_cancel₀ h2piI (hθ.symm.trans hm))
      exact hdvd (Int.natCast_dvd_natCast.mp ⟨m, by rw [hint, mul_comm]⟩)
    have hpow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨(a : ℤ), by simp only [θ, Int.cast_natCast]; push_cast; field_simp [hN_c]⟩
    have hsum0 : ∑ j ∈ Finset.range N, ζ ^ j = 0 :=
      (mul_eq_zero.mp (by rw [geom_sum_mul, hpow, sub_self])).resolve_right
        (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, Complex.zero_re]

/-- In $RO(C_N)$, the zero-winding rotation representation $\lambda(0)$ equals $2 \cdot [1]$. -/
theorem of_cyclicPlaneRep_zero (N : ℕ) [NeZero N] :
    SplitK0.of (cyclicPlaneRep N 0) = 2 • SplitK0.of (cyclicTrivRep N) := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod N, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  simp [two_smul]; norm_num

/-- Periodicity of rotation representations in $RO(C_N)$: $[\lambda(j + N)] = [\lambda(j)]$. -/
theorem of_cyclicPlaneRep_add_period (N j : ℕ) [NeZero N] :
    SplitK0.of (cyclicPlaneRep N (j + N)) = SplitK0.of (cyclicPlaneRep N j) := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod N, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  simp only [repRingCharacter_cyclicPlaneRep]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show 2 * Real.pi * ((j + N : ℕ) : ℝ) * (x.val : ℝ) / (N : ℝ) =
      2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ) + (x.val : ℝ) * (2 * Real.pi) by
        push_cast; field_simp [hN], Real.cos_add_nat_mul_two_pi]

/-- Reflection symmetry in $RO(C_N)$: for $j \le N$, $[\lambda(N - j)] = [\lambda(j)]$. -/
theorem of_cyclicPlaneRep_sub (N j : ℕ) [NeZero N] (hj : j ≤ N) :
    SplitK0.of (cyclicPlaneRep N (N - j)) = SplitK0.of (cyclicPlaneRep N j) := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod N, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  simp only [repRingCharacter_cyclicPlaneRep]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show 2 * Real.pi * ((N - j : ℕ) : ℝ) * (x.val : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ)) + (x.val : ℝ) * (2 * Real.pi) by
        rw [Nat.cast_sub hj]; field_simp [hN]; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- Full-period sum identity in $RO(C_N)$: $\sum_{j=1}^{N} [\lambda(j)] = 2 [\rho_N]$. -/
theorem sum_Icc_of_cyclicPlaneRep_eq_two_smul_regRep (N : ℕ) [NeZero N] :
    ∑ j ∈ Finset.Icc 1 N, SplitK0.of (cyclicPlaneRep N j) =
      2 • SplitK0.of (cyclicRegRep N) := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod N, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  rw [map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, repRingCharacter_cyclicRegRep,
    nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [repRingCharacter_cyclicPlaneRep]
  rw [← Finset.mul_sum]; congr 1
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let f : ℕ → ℝ := fun j ↦ Real.cos (2 * Real.pi * (j : ℝ) * (x.val : ℝ) / (N : ℝ))
  have hfN : f N = f 0 := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [f, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
    rw [show 2 * Real.pi * (N : ℝ) * (x.val : ℝ) / (N : ℝ) =
        0 + (x.val : ℝ) * (2 * Real.pi) by field_simp [hN]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hIcc : ∑ j ∈ Finset.Icc 1 N, f j = ∑ j ∈ Finset.range N, f j := by
    rw [show Finset.Icc 1 N = insert N (Finset.Ico 1 N) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), hfN, ← Finset.sum_insert (by simp : 0 ∉ Finset.Ico 1 N),
      show insert 0 (Finset.Ico 1 N) = Finset.range N by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
  change ∑ j ∈ Finset.Icc 1 N, f j = _
  rw [hIcc, sum_cos_two_pi_div]
  have hdvd_iff : N ∣ x.val ↔ Multiplicative.ofAdd x = 1 :=
    ⟨fun h ↦ by rw [(ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x))]; rfl,
     fun h ↦ by rw [show x = 0 by simpa using congrArg Multiplicative.toAdd h]; simp⟩
  by_cases h : N ∣ x.val <;> simp [h, hdvd_iff.mp, mt hdvd_iff.mpr]

/-- Regular-representation decomposition in $RO(C_N)$ for any odd integer $N$:
$[\rho_N] = [1] + \sum_{j=1}^{(N-1)/2} [\lambda(j)]$. -/
theorem of_cyclicRegRep_eq_triv_add_sum_planeRep_of_odd {N : ℕ} (hN : Odd N) :
    have : NeZero N := ⟨by rcases hN with ⟨m, rfl⟩; omega⟩
    SplitK0.of (cyclicRegRep N) =
      SplitK0.of (cyclicTrivRep N) +
        ∑ j ∈ Finset.Icc 1 ((N - 1) / 2), SplitK0.of (cyclicPlaneRep N j) := by
  dsimp only
  have : NeZero N := ⟨by rcases hN with ⟨m, rfl⟩; omega⟩
  rcases hN with ⟨M, rfl⟩
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  have htwo : 2 • SplitK0.of (cyclicRegRep (2 * M + 1)) =
      2 • (SplitK0.of (cyclicTrivRep (2 * M + 1)) +
        ∑ j ∈ Finset.Icc 1 M, SplitK0.of (cyclicPlaneRep (2 * M + 1) j)) := by
    rw [← sum_Icc_of_cyclicPlaneRep_eq_two_smul_regRep (2 * M + 1),
      show Finset.Icc 1 (2 * M + 1) = insert (2 * M + 1) (Finset.Icc 1 (2 * M)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp),
      show Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hlast : SplitK0.of (cyclicPlaneRep (2 * M + 1) (2 * M + 1)) =
        2 • SplitK0.of (cyclicTrivRep (2 * M + 1)) := by
      simpa using (of_cyclicPlaneRep_add_period (2 * M + 1) 0).trans
        (of_cyclicPlaneRep_zero (2 * M + 1))
    have hupper : ∑ j ∈ Finset.Icc (M + 1) (2 * M), SplitK0.of (cyclicPlaneRep (2 * M + 1) j) =
        ∑ j ∈ Finset.Icc 1 M, SplitK0.of (cyclicPlaneRep (2 * M + 1) j) :=
      Finset.sum_bij (fun j _ ↦ 2 * M + 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun b hb ↦ ⟨2 * M + 1 - b, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩)
        fun j hj ↦ (of_cyclicPlaneRep_sub (2 * M + 1) j
          (by simp only [Finset.mem_Icc] at hj; omega)).symm
    rw [hlast, hupper, smul_add]; simp only [two_smul]
  apply repRingCharacter_injective
  ext g
  have hchar := congrFun (congrArg (repRingCharacter ℝ (Multiplicative (ZMod (2 * M + 1)))) htwo) g
  rw [map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat] at hchar
  linarith

/-- Regular-representation decomposition in $RO(C_{p^k})$ for any odd prime $p$ and $k$:
$[\rho_{p^k}] = [1] + \sum_{j=1}^{(p^k - 1)/2} [\lambda(j)]$. -/
theorem of_cyclicRegRep_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    SplitK0.of (cyclicRegRep (p ^ k)) =
      SplitK0.of (cyclicTrivRep (p ^ k)) +
        ∑ j ∈ Finset.Icc 1 ((p ^ k - 1) / 2), SplitK0.of (cyclicPlaneRep (p ^ k) j) :=
  of_cyclicRegRep_eq_triv_add_sum_planeRep_of_odd ((hp.odd_of_ne_two hp_odd).pow)

end RepRingIdentities

/-! ### 3. Prime-Power Subgroup Inclusions and Integer Fixed-Point Dimensions -/

section SubgroupFixedDim

/-- Canonical inclusion homomorphism $C_{p^m} \hookrightarrow C_{p^k}$ for $m \le k$, sending
$\mathrm{ofAdd}\ x$ to $\mathrm{ofAdd}(p^{k-m} x)$. -/
def cyclicSubgroupHom (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) :
    Multiplicative (ZMod (p ^ m)) →* Multiplicative (ZMod (p ^ k)) where
  toFun g :=
    Multiplicative.ofAdd (((p ^ (k - m) * (Multiplicative.toAdd g).val : ℕ) : ZMod (p ^ k)))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    set x := Multiplicative.toAdd g₁; set y := Multiplicative.toAdd g₂
    change Multiplicative.ofAdd (((p ^ (k - m) * (x + y).val : ℕ) : ZMod (p ^ k))) =
      Multiplicative.ofAdd (((p ^ (k - m) * x.val : ℕ) : ZMod (p ^ k)) +
        ((p ^ (k - m) * y.val : ℕ) : ZMod (p ^ k)))
    congr 1
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff']
    have hmod : (x + y).val ≡ x.val + y.val [MOD p ^ m] := by
      rw [ZMod.val_add]; exact Nat.mod_modEq (x.val + y.val) (p ^ m)
    have hmul := Nat.ModEq.mul_left' (p ^ (k - m)) hmod
    rwa [← pow_add, Nat.sub_add_cancel hm] at hmul

@[simp, grind =] theorem cyclicSubgroupHom_apply (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k)
    (x : ZMod (p ^ m)) :
    cyclicSubgroupHom p hm (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (((p ^ (k - m) * x.val : ℕ) : ZMod (p ^ k))) := rfl

private lemma pow_sub_mul_val_lt {p m k : ℕ} [NeZero p] (hm : m ≤ k) (x : ZMod (p ^ m)) :
    p ^ (k - m) * x.val < p ^ k := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  calc p ^ (k - m) * x.val < p ^ (k - m) * p ^ m :=
        Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _)
    _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- The canonical subgroup inclusion $C_{p^m} \hookrightarrow C_{p^k}$ is injective. -/
theorem cyclicSubgroupHom_injective (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) :
    Function.Injective (cyclicSubgroupHom p hm) := by
  intro g₁ g₂ h
  obtain ⟨x, rfl⟩ : ∃ x : ZMod (p ^ m), Multiplicative.ofAdd x = g₁ :=
    ⟨Multiplicative.toAdd g₁, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : ZMod (p ^ m), Multiplicative.ofAdd y = g₂ :=
    ⟨Multiplicative.toAdd g₂, rfl⟩
  simp only [cyclicSubgroupHom_apply] at h
  have h1 := congrArg ZMod.val (Multiplicative.ofAdd.injective h)
  rw [ZMod.val_natCast_of_lt (pow_sub_mul_val_lt hm x),
    ZMod.val_natCast_of_lt (pow_sub_mul_val_lt hm y)] at h1
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective (p ^ m)
    (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _) h1))

@[simp] theorem cyclicSubgroupHom_refl (p : ℕ) [NeZero p] (k : ℕ) :
    cyclicSubgroupHom p (le_refl k) = MonoidHom.id (Multiplicative (ZMod (p ^ k))) := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x : ZMod (p ^ k), Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  simp

@[simp] theorem cyclicSubgroupHom_comp (p : ℕ) [NeZero p] {m₁ m₂ k : ℕ}
    (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ k) :
    (cyclicSubgroupHom p h₂).comp (cyclicSubgroupHom p h₁) =
      cyclicSubgroupHom p (h₁.trans h₂) := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x : ZMod (p ^ m₁), Multiplicative.ofAdd x = g :=
    ⟨Multiplicative.toAdd g, rfl⟩
  simp only [MonoidHom.comp_apply, cyclicSubgroupHom_apply]
  congr 1
  rw [ZMod.val_natCast_of_lt (pow_sub_mul_val_lt h₁ x), ← mul_assoc, ← pow_add,
    show k - m₂ + (m₂ - m₁) = k - m₁ by omega]

/-- Integer-valued $C_{p^m}$-fixed-point dimension on $RO(C_{p^k})$: the unique additive
homomorphism `repRing ℝ C_{p^k} →+ ℤ` whose cast to `ℝ` equals the character pairing with `1`
after restriction to $C_{p^m}$. -/
noncomputable def repRingFixedDim (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) :
    repRing ℝ (Multiplicative (ZMod (p ^ k))) →+ ℤ :=
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  { toFun := fun x ↦
      Classical.choose (exists_intCast_eq_repRingPairing
        (repRingRes ℝ (cyclicSubgroupHom p hm) x) 1)
    map_zero' := by
      apply Int.cast_injective (α := ℝ)
      rw [Classical.choose_spec (exists_intCast_eq_repRingPairing _ _)]; simp
    map_add' := fun x y ↦ by
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_add,
        Classical.choose_spec (exists_intCast_eq_repRingPairing
          (repRingRes ℝ (cyclicSubgroupHom p hm) (x + y)) 1),
        Classical.choose_spec (exists_intCast_eq_repRingPairing
          (repRingRes ℝ (cyclicSubgroupHom p hm) x) 1),
        Classical.choose_spec (exists_intCast_eq_repRingPairing
          (repRingRes ℝ (cyclicSubgroupHom p hm) y) 1)]
      simp }

@[simp] theorem intCast_repRingFixedDim (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k)
    (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
    ((repRingFixedDim p hm x : ℤ) : ℝ) =
      repRingPairing ℝ (Multiplicative (ZMod (p ^ m)))
        (repRingRes ℝ (cyclicSubgroupHom p hm) x) 1 := by
  dsimp only
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  exact Classical.choose_spec
    (exists_intCast_eq_repRingPairing (repRingRes ℝ (cyclicSubgroupHom p hm) x) 1)

/-- On an actual representation class `[V]`, `repRingFixedDim p hm` computes
$\dim_{\mathbb{R}} V^{C_{p^m}}$. -/
theorem repRingFixedDim_of (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k)
    (V : FDRep ℝ (Multiplicative (ZMod (p ^ k)))) :
    repRingFixedDim p hm (SplitK0.of V) =
      (Module.finrank ℝ (Representation.invariants (V.ρ.comp (cyclicSubgroupHom p hm))) : ℤ) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  have : Invertible (Nat.card (Multiplicative (ZMod (p ^ m))) : ℝ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, repRingRes_of, repRingPairing_of_one_eq_finrank_invariants,
    Int.cast_natCast]
  rfl

@[simp] theorem repRingFixedDim_repRingRes (p : ℕ) [NeZero p] {m₁ m₂ k : ℕ}
    (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ k) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    repRingFixedDim p h₁ (repRingRes ℝ (cyclicSubgroupHom p h₂) x) =
      repRingFixedDim p (h₁.trans h₂) x := by
  have : NeZero (p ^ m₁) := ⟨pow_ne_zero m₁ (NeZero.ne p)⟩
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, intCast_repRingFixedDim, ← RingHom.comp_apply,
    ← repRingRes_comp, cyclicSubgroupHom_comp]

@[simp] theorem repRingFixedDim_zero_eq_rank (p : ℕ) [NeZero p] (k : ℕ)
    (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    repRingFixedDim p (Nat.zero_le k) x = repRingRank ℝ (Multiplicative (ZMod (p ^ k))) x := by
  have : NeZero (p ^ 0) := ⟨by simp⟩
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, repRingPairing_apply]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ 0))) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card, pow_zero]
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod (p ^ 0)))) = {1} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ : ∃ y : ZMod (p ^ 0), Multiplicative.ofAdd y = g :=
      ⟨Multiplicative.toAdd g, rfl⟩
    have hlt : y.val < 1 := by simpa only [pow_zero] using ZMod.val_lt y
    exact congrArg Multiplicative.ofAdd ((ZMod.val_eq_zero y).mp (Nat.lt_one_iff.mp hlt))
  rw [hcard, Nat.cast_one, inv_one, one_mul, huniv, Finset.sum_singleton, map_one, Pi.one_apply,
    mul_one, repRingCharacter_repRingRes_apply, map_one, repRingCharacter_apply_one]

@[simp] theorem repRingFixedDim_one (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) :
    repRingFixedDim p hm (1 : repRing ℝ (Multiplicative (ZMod (p ^ k)))) = 1 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, repRingPairing_apply, Int.cast_one]
  simp only [map_one, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- The $C_{p^m}$-fixed-point dimension of $\lambda(j)$ is `2` if $p^m \mid j$ and `0` else. -/
theorem repRingFixedDim_cyclicPlaneRep (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) (j : ℕ) :
    repRingFixedDim p hm (SplitK0.of (cyclicPlaneRep (p ^ k) j)) =
      if p ^ m ∣ j then 2 else 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, repRingPairing_apply]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hsum : ∑ g : Multiplicative (ZMod (p ^ m)),
      repRingCharacter ℝ (Multiplicative (ZMod (p ^ m)))
        (repRingRes ℝ (cyclicSubgroupHom p hm) (SplitK0.of (cyclicPlaneRep (p ^ k) j))) g *
        repRingCharacter ℝ (Multiplicative (ZMod (p ^ m))) 1 g⁻¹ =
      2 * ∑ y ∈ Finset.range (p ^ m),
        Real.cos (2 * Real.pi * (y : ℝ) * (j : ℝ) / ((p ^ m : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun g _ ↦ (Multiplicative.toAdd g).val)
      (fun g _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
      (fun _ _ _ _ h ↦ congrArg Multiplicative.ofAdd (ZMod.val_injective (p ^ m) h))
      (fun y hy ↦ ⟨Multiplicative.ofAdd (y : ZMod (p ^ m)), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)⟩)
      fun g _ ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : ZMod (p ^ m), Multiplicative.ofAdd x = g :=
      ⟨Multiplicative.toAdd g, rfl⟩
    simp only [map_one, Pi.one_apply, mul_one, repRingCharacter_repRingRes_apply,
      cyclicSubgroupHom_apply, repRingCharacter_cyclicPlaneRep]
    rw [ZMod.val_natCast_of_lt (pow_sub_mul_val_lt hm x), toAdd_ofAdd]
    congr 1
    have hpm : ((p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p ^ m))
    have hkm : ((p ^ (k - m) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (k - m) (NeZero.ne p))
    have hpk : ((p ^ k : ℕ) : ℝ) = ((p ^ (k - m) : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hm] : p ^ k = p ^ (k - m) * p ^ m)
    rw [Nat.cast_mul, hpk]; field_simp [hpm, hkm]
  rw [hcard, hsum, sum_cos_two_pi_div]
  have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  split_ifs
  · push_cast; field_simp [hpm]
  · simp

/-- The $C_{p^m}$-fixed-point dimension of `cyclicRegRep (p ^ k)` is $p^{k-m}$. -/
@[simp] theorem repRingFixedDim_cyclicRegRep (p : ℕ) [NeZero p] {m k : ℕ} (hm : m ≤ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
    repRingFixedDim p hm (SplitK0.of (cyclicRegRep (p ^ k))) = ((p ^ (k - m) : ℕ) : ℤ) := by
  dsimp only
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  apply Int.cast_injective (α := ℝ)
  rw [intCast_repRingFixedDim, repRingPairing_apply, Int.cast_natCast]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hterm (g : Multiplicative (ZMod (p ^ m))) :
      repRingCharacter ℝ (Multiplicative (ZMod (p ^ m)))
        (repRingRes ℝ (cyclicSubgroupHom p hm) (SplitK0.of (cyclicRegRep (p ^ k)))) g *
        repRingCharacter ℝ (Multiplicative (ZMod (p ^ m))) 1 g⁻¹ =
      if g = 1 then ((p ^ k : ℕ) : ℝ) else 0 := by
    simp only [map_one, Pi.one_apply, mul_one, repRingCharacter_repRingRes_apply,
      repRingCharacter_cyclicRegRep]
    have hiff : cyclicSubgroupHom p hm g = 1 ↔ g = 1 :=
      (cyclicSubgroupHom_injective p hm).eq_iff' (map_one _)
    by_cases hg : g = 1 <;> simp [hg, mt hiff.mp]
  simp_rw [hterm]
  rw [hcard, Finset.sum_ite_eq' Finset.univ (1 : Multiplicative (ZMod (p ^ m)))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hpm : ((p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p ^ m))
  have hpk : ((p ^ k : ℕ) : ℝ) = ((p ^ (k - m) : ℕ) : ℝ) * ((p ^ m : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hm] : p ^ k = p ^ (k - m) * p ^ m)
  rw [hpk]; field_simp [hpm]

private lemma even_finrank_of_pow_eq_one_no_fixed {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {p : ℕ} (hp : Odd p) (T : Module.End ℝ U)
    (hTp : T ^ p = 1) (hfix : ∀ u : U, T u = u → u = 0) :
    Even (Module.finrank ℝ U) := by
  by_contra hnot
  have hodd : Odd T.charpoly.natDegree := by
    rw [T.charpoly_natDegree]; exact Nat.not_even_iff_odd.mp hnot
  obtain ⟨μ, hμ⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  obtain ⟨u, hu⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr hμ).exists_hasEigenvector
  have hpow : u = μ ^ p • u := by simpa [hTp] using (hu.pow_apply p)
  have hμp : μ ^ p = 1 := by
    by_contra hne
    exact hu.2 ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hpow, sub_self])).resolve_left
      (sub_ne_zero.mpr hne))
  have hμ1 : μ = 1 := hp.pow_injective (show μ ^ p = (1 : ℝ) ^ p by rw [hμp, one_pow])
  exact hu.2 (hfix u (by simpa [hμ1] using hu.apply_eq_smul))

/-- **Fixed-point parity theorem for odd primes**: for any odd prime $p$, $m < k$, and virtual
representation $x \in RO(C_{p^k})$, $\dim x^{C_{p^m}} - \dim x^{C_{p^{m+1}}}$ is even. -/
theorem two_dvd_repRingFixedDim_sub_succ {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {m k : ℕ} (hm : m < k) (x : repRing ℝ (Multiplicative (ZMod (p ^ k)))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (2 : ℤ) ∣ repRingFixedDim p hm.le x - repRingFixedDim p hm x := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  induction x using SplitK0.induction_on with
  | zero => simp
  | add a b ha hb => simpa [map_add, sub_add_sub_comm] using dvd_add ha hb
  | neg a ha =>
    rw [map_neg, map_neg, show -repRingFixedDim p hm.le a - -repRingFixedDim p hm a =
      -(repRingFixedDim p hm.le a - repRingFixedDim p hm a) by ring]
    exact dvd_neg.mpr ha
  | of V =>
    rw [repRingFixedDim_of, repRingFixedDim_of]
    set W := Representation.invariants (V.ρ.comp (cyclicSubgroupHom p hm.le))
    set g : Multiplicative (ZMod (p ^ k)) :=
      cyclicSubgroupHom p hm (Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1))))
    have hinvW : ∀ w ∈ W, V.ρ g w ∈ W := fun w hw h ↦ by
      change V.ρ (cyclicSubgroupHom p hm.le h) (V.ρ g w) = V.ρ g w
      rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
      exact congrArg (V.ρ g) (hw h)
    let T : Module.End ℝ W := (V.ρ g).restrict hinvW
    have hgp : g ^ p = cyclicSubgroupHom p hm.le (Multiplicative.ofAdd (1 : ZMod (p ^ m))) := by
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
      have hg1 : (1 : ZMod (p ^ (m + 1))).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m))
      have hlhs : g ^ p = Multiplicative.ofAdd ((p ^ (k - m) : ℕ) : ZMod (p ^ k)) := by
        simp only [g, cyclicSubgroupHom_apply, hg1, mul_one, ← ofAdd_nsmul, nsmul_eq_mul]
        congr 1; rw [← Nat.cast_mul, ← pow_succ', show k - (m + 1) + 1 = k - m by omega]
      rw [hlhs, cyclicSubgroupHom_apply]; congr 1
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have h1m : (1 : ZMod (p ^ m)).val = 1 := by
          simpa using ZMod.val_natCast_of_lt (one_lt_pow₀ hp.one_lt hm0)
        rw [h1m, mul_one]
    have hTpow : ∀ n : ℕ, ∀ w : W, ((T ^ n) w).1 = V.ρ (g ^ n) w.1 := fun n w ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
        exact congrArg (V.ρ g) ih
    have hTp : T ^ p = 1 := by
      ext w; rw [hTpow p w, hgp]; exact w.2 (Multiplicative.ofAdd (1 : ZMod (p ^ m)))
    let P : Module.End ℝ W := (p : ℝ)⁻¹ • ∑ i ∈ Finset.range p, T ^ i
    have hshift (w : W) :
        ∑ i ∈ Finset.range p, (T ^ (i + 1)) w = ∑ i ∈ Finset.range p, (T ^ i) w := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      have hrp : Finset.range p = Finset.range (q + 1) := congrArg Finset.range hq
      rw [hrp, Finset.sum_range_succ, Finset.sum_range_succ' (fun i ↦ (T ^ i) w) q,
        show q + 1 = p from hq.symm, pow_zero, hTp]
    have hTP : T ∘ₗ P = P := by
      refine LinearMap.ext fun w ↦ ?_
      simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1
      rw [← hshift w]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_apply_eq_comp]
    have hPT : P ∘ₗ T = P := by
      refine LinearMap.ext fun w ↦ ?_
      simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      rw [← hshift w]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, mul_apply_eq_comp]
    have hP_fix (w : W) (hw : T w = w) : P w = w := by
      have hpow : ∀ i : ℕ, (T ^ i) w = w := fun i ↦ by
        induction i with | zero => simp | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hw]
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hpow, Finset.sum_const,
        Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
        one_smul]
    have hmemW (v : Representation.invariants (V.ρ.comp (cyclicSubgroupHom p hm))) : v.1 ∈ W :=
      fun h ↦ by
        change V.ρ (cyclicSubgroupHom p hm.le h) v.1 = v.1
        rw [show cyclicSubgroupHom p hm.le h =
          cyclicSubgroupHom p hm (cyclicSubgroupHom p (Nat.le_succ m) h) by
          rw [← MonoidHom.comp_apply, cyclicSubgroupHom_comp]]
        exact v.2 _
    have hrange_eq : Module.finrank ℝ (LinearMap.range P) =
        Module.finrank ℝ (Representation.invariants (V.ρ.comp (cyclicSubgroupHom p hm))) :=
      LinearEquiv.finrank_eq
        { toFun := fun v ↦ ⟨v.1.1, fun h ↦ by
            obtain ⟨x, rfl⟩ : ∃ x : ZMod (p ^ (m + 1)), Multiplicative.ofAdd x = h :=
              ⟨Multiplicative.toAdd h, rfl⟩
            obtain ⟨w, hw⟩ := v.2
            have hTv : T v.1 = v.1 := by rw [← hw]; exact LinearMap.congr_fun hTP w
            have hgv : V.ρ g v.1.1 = v.1.1 := congrArg Subtype.val hTv
            have hgn : ∀ n : ℕ, V.ρ (g ^ n) v.1.1 = v.1.1 := fun n ↦ by
              induction n with
              | zero => simp
              | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, hgv]
            have hxpow : cyclicSubgroupHom p hm (Multiplicative.ofAdd x) = g ^ x.val := by
              simp only [g, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
            change V.ρ (cyclicSubgroupHom p hm (Multiplicative.ofAdd x)) v.1.1 = v.1.1
            rw [hxpow, hgn x.val]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦ ⟨⟨v.1, hmemW v⟩, ⟨⟨v.1, hmemW v⟩,
            hP_fix _ (Subtype.ext (v.2 (Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1))))))⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let TU : Module.End ℝ (LinearMap.ker P) := T.restrict fun u hu ↦ by
      rw [LinearMap.mem_ker] at hu ⊢
      simpa only [LinearMap.comp_apply, hu] using LinearMap.congr_fun hPT u
    have hTUp : TU ^ p = 1 := by
      ext u
      have hpow : ∀ n : ℕ, ((TU ^ n) u).1 = (T ^ n) u.1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          exact congrArg T ih
      rw [hpow p, hTp]; rfl
    have heven := even_finrank_of_pow_eq_one_no_fixed (hp.odd_of_ne_two hp_odd) TU hTUp
      fun u hu ↦ Subtype.ext ((hP_fix u.1 (congrArg Subtype.val hu)).symm.trans
        (LinearMap.mem_ker.mp u.2))
    have hrk := LinearMap.finrank_range_add_finrank_ker P
    rw [hrange_eq] at hrk
    rcases heven with ⟨r, hr⟩
    exact ⟨(r : ℤ), by omega⟩

end SubgroupFixedDim

end AlgebraicTopology
