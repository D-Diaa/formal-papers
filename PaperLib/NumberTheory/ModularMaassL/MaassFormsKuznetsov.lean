module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import PaperLib.NumberTheory.ModularMaassL.HolomorphicNewformsHecke
public import PaperLib.NumberTheory.Sieve.Kloosterman

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Cusps
import TauCeti.NumberTheory.ModularForms.LFunction.Abscissa
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.Petersson.Eigenbasis

/-!
# Petersson Kloosterman–Bessel Series, Kuznetsov Transforms, and Holomorphic Voronoï Summation

Develops the Kloosterman–Bessel harmonic-analysis and summation toolkit on $\Gamma_0(N)$ under
standard Lean axioms:

1. **Nebentypus-twisted Kloosterman sums and Petersson orthonormal bases**:
   `nebentypusKloostermanSum`, specialization to `Int.kloostermanSum`, symmetry
   $S_\chi(m, n; c) = S_{\chi^{-1}}(n, m; c)$, modulus bound, `peterssonKloostermanTerm`,
   absolute convergence for $k \ge 3$, `IsPeterssonOrthonormalBasis` existence and basis
   invariance, and non-degeneracy on $S_{12}(\mathrm{SL}_2(\mathbb{Z}))$.
2. **Parity sharpness for the Petersson Kloosterman–Bessel identity**:
   the parity-sharpness counterexample `not_petersson_trace_without_parity` proved under standard
   Lean axioms.
3. **Kuznetsov spectral test functions and $J$/$K$-Bessel integral transforms**:
   `IsKuznetsovTestFunction`, Gaussian witness $e^{-s^2}$, `kuznetsovDeltaWeight` and its
   integrability, `kuznetsovPlusTransform`, and `kuznetsovMinusTransform` with integrability.
4. **Holomorphic Voronoï–Hankel transform and cusp-switching slash identity**:
   `voronoiBesselTransform`, arbitrary polynomial decay `voronoiBesselTransform_rapid_decay` via
   iterated Bessel integration by parts, `summable_norm_voronoiDualSeries` for all weights
   $k \in \mathbb{N}$ under standard Lean axioms, and `voronoiCuspMatrix` with
   `slash_voronoiCuspMatrix_apply`.

## Main declarations

- `ModularForm.nebentypusKloostermanSum`, `ModularForm.peterssonKloostermanTerm`,
  `ModularForm.IsPeterssonOrthonormalBasis`,
  `ModularForm.exists_isPeterssonOrthonormalBasis`,
  `ModularForm.exists_isPeterssonOrthonormalBasis_levelOne_twelve_pos`,
  `ModularForm.sum_qExpansion_eq_of_isPeterssonOrthonormalBasis`
- `ModularForm.not_petersson_trace_without_parity`
- `ModularForm.IsKuznetsovTestFunction`, `ModularForm.kuznetsovDeltaWeight`,
  `ModularForm.kuznetsovPlusTransform`, `ModularForm.kuznetsovMinusTransform`
- `ModularForm.voronoiBesselTransform`, `ModularForm.voronoiBesselTransform_rapid_decay`,
  `ModularForm.summable_norm_voronoiDualSeries`, `ModularForm.voronoiCuspMatrix`,
  `ModularForm.slash_voronoiCuspMatrix_apply`
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup
open MeasureTheory Set Subgroup TauCeti
open scoped ContDiff MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Nebentypus Kloosterman Sums, Petersson Series, and Orthonormal Bases -/

/-- **Nebentypus-twisted Kloosterman sum** $S_\chi(m, n; c)$ at level $N$ ($0$ if $c = 0$ or
$N \nmid c$). -/
def nebentypusKloostermanSum {N : ℕ} (χ : MulChar (ZMod N) ℂ) (m n : ℤ) : ℕ → ℂ
  | 0 => 0
  | c + 1 => if h : N ∣ c + 1 then ∑ x : (ZMod (c + 1))ˣ,
      χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
        ZMod.stdExpChar (c + 1) ((m : ZMod (c + 1)) * ↑x⁻¹ + (n : ZMod (c + 1)) * x) else 0

@[simp, grind =]
theorem nebentypusKloostermanSum_zero {N : ℕ}
    (χ : MulChar (ZMod N) ℂ) (m n : ℤ) : nebentypusKloostermanSum χ m n 0 = 0 := rfl

/-- Explicit unit-sum formula for `nebentypusKloostermanSum` for nonzero modulus $c$. -/
theorem nebentypusKloostermanSum_eq_sum {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) [NeZero c] : nebentypusKloostermanSum χ m n c =
      if h : N ∣ c then ∑ x : (ZMod c)ˣ, χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
        ZMod.stdExpChar c ((m : ZMod c) * ↑x⁻¹ + (n : ZMod c) * (x : ZMod c)) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne c); rfl

/-- Specialization of `nebentypusKloostermanSum` at $\chi = 1$ to `Int.kloostermanSum`. -/
theorem nebentypusKloostermanSum_one {N : ℕ} (m n : ℤ) (c : ℕ) [NeZero c] :
    nebentypusKloostermanSum (1 : MulChar (ZMod N) ℂ) m n c =
      if N ∣ c then Int.kloostermanSum m n c else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne c)
  dsimp [nebentypusKloostermanSum]; split_ifs with h
  · rw [Int.kloostermanSum_eq_sum, inv_one]
    refine Fintype.sum_equiv (Equiv.inv (ZMod (k + 1))ˣ) _ _ fun x ↦ ?_
    have hu : IsUnit ((x : ZMod (k + 1)).cast : ZMod N) :=
      (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x).isUnit
    rw [MulChar.one_apply hu, one_mul]; simp [Equiv.inv_apply]
  · rfl

/-- Level-one specialization of `nebentypusKloostermanSum` to `Int.kloostermanSum`. -/
theorem nebentypusKloostermanSum_levelOne (χ : (ZMod 1)ˣ →* ℂˣ) (m n : ℤ) (c : ℕ) [NeZero c] :
    nebentypusKloostermanSum (MulChar.ofUnitHom χ) m n c = Int.kloostermanSum m n c := by
  have hχ : MulChar.ofUnitHom χ = (1 : MulChar (ZMod 1) ℂ) := by
    ext x; simp [Subsingleton.elim x 1]
  rw [hχ, nebentypusKloostermanSum_one, ite_eq_left_iff]; exact fun h ↦ absurd (one_dvd c) h

/-- Twisted symmetry $S_\chi(m, n; c) = S_{\chi^{-1}}(n, m; c)$ under standard Lean axioms. -/
theorem nebentypusKloostermanSum_comm {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) :
    nebentypusKloostermanSum χ m n c = nebentypusKloostermanSum χ⁻¹ n m c := by
  rcases c with _ | k; · rfl
  · dsimp [nebentypusKloostermanSum]; split_ifs with h
    · rw [inv_inv]; refine Fintype.sum_equiv (Equiv.inv (ZMod (k + 1))ˣ) _ _ fun x ↦ ?_
      let u := Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x
      have hu : (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom (Equiv.inv _ x) : ZMod N) =
          ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by simp [u, Equiv.inv_apply]
      have hc : χ⁻¹ (u : ZMod N) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        rw [MulChar.inv_apply_eq_inv']
        exact (eq_inv_of_mul_eq_one_right (by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])).symm
      change χ⁻¹ (u : ZMod N) * _ = χ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom
        (Equiv.inv _ x) : ZMod N) * _
      rw [hu, hc]; simp [Equiv.inv_apply, add_comm]
    · rfl

/-- Trivial modulus bound $\|S_\chi(m, n; c)\| \le c$ under standard Lean axioms. -/
theorem norm_nebentypusKloostermanSum_le {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (m n : ℤ) (c : ℕ) : ‖nebentypusKloostermanSum (MulChar.ofUnitHom χ) m n c‖ ≤ c := by
  rcases c with _ | k; · simp
  · dsimp [nebentypusKloostermanSum]; split_ifs with h
    · refine (norm_sum_le _ _).trans ?_
      have ht : ∀ x : (ZMod (k + 1))ˣ,
          ‖(MulChar.ofUnitHom χ)⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
            ZMod.stdExpChar (k + 1)
              ((m : ZMod (k + 1)) * ↑x⁻¹ + (n : ZMod (k + 1)) * x)‖ ≤ 1 := fun x ↦ by
        rw [norm_mul, ZMod.norm_stdExpChar, mul_one, ← MulChar.ofUnitHom_inv, MulChar.ofUnitHom_coe]
        exact (Complex.norm_eq_one_of_pow_eq_one (by
          norm_cast; rw [← map_pow, pow_card_eq_one, map_one, Units.val_one])
          Fintype.card_pos.ne').le
      have hc : (Fintype.card (ZMod (k + 1))ˣ : ℝ) ≤ (k + 1 : ℕ) := by
        exact_mod_cast (Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq
          (ZMod.card _)
      exact ((Finset.sum_le_sum fun x _ ↦ ht x).trans_eq (by simp)).trans hc
    · simp only [norm_zero]; positivity

/-- The $c$-th **Petersson Kloosterman–Bessel summand** of weight $k$. -/
def peterssonKloostermanTerm {N : ℕ} (k : ℕ) (χ : MulChar (ZMod N) ℂ)
    (m n c : ℕ) : ℂ :=
  (nebentypusKloostermanSum χ (m : ℤ) (n : ℤ) c / (c : ℂ)) *
    (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) : ℂ)

theorem peterssonKloostermanTerm_def {N : ℕ} (k : ℕ) (χ : MulChar (ZMod N) ℂ)
    (m n c : ℕ) : peterssonKloostermanTerm k χ m n c =
      (nebentypusKloostermanSum χ (m : ℤ) (n : ℤ) c / (c : ℂ)) *
        (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) : ℂ) := rfl

/-- Unconditional absolute convergence of the Petersson Kloosterman–Bessel series ($k \ge 3$). -/
theorem summable_norm_peterssonKloostermanTerm {N k : ℕ} [NeZero N] (hk : 3 ≤ k)
    (χ : (ZMod N)ˣ →* ℂˣ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Summable fun c : ℕ ↦ ‖peterssonKloostermanTerm k (MulChar.ofUnitHom χ) m n c‖ := by
  let A := 4 * Real.pi * Real.sqrt ((m : ℝ) * n); have hA : 0 < A := by dsimp [A]; positivity
  let C := (A / 2) ^ ((k : ℝ) - 1) / Real.Gamma k
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < k))).le
  refine ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0; · simp [peterssonKloostermanTerm_def]
  · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_re : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    rw [peterssonKloostermanTerm_def, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := Real.abs_besselJ_le_div_Gamma (ν := (k : ℝ) - 1) (x := A / c)
      (by linarith) (div_pos hA hc_pos)
    rw [show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
      show A / (c : ℝ) / 2 = (A / 2) * (c : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hc_pos.le), Real.inv_rpow hc_pos.le] at h1
    refine (mul_le_mul ((div_le_one hc_pos).mpr (norm_nebentypusKloostermanSum_le χ m n c))
      (h1.trans ?_) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [div_eq_mul_inv, mul_right_comm]; refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.rpow_natCast (c : ℝ) 2]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos 2) (Real.rpow_le_rpow_of_exponent_le hc1 hk_re)

/-- Orthonormality predicate for a basis of `cuspFormCharSpace k χ` under `peterssonInnerCosets`. -/
def IsPeterssonOrthonormalBasis {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {ι : Type*} (B : Module.Basis ι ℂ (cuspFormCharSpace (N := N) k χ)) : Prop := ∀ i j : ι,
  CuspForm.peterssonInnerCosets (B i).1 (B j).1 = @ite ℂ (i = j) (Classical.propDecidable _) 1 0

@[simp, grind =]
theorem isPeterssonOrthonormalBasis_iff {N : ℕ} [NeZero N] {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {ι : Type*} (B : Module.Basis ι ℂ (cuspFormCharSpace (N := N) k χ)) :
    IsPeterssonOrthonormalBasis B ↔ ∀ i j : ι, CuspForm.peterssonInnerCosets (B i).1 (B j).1 =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := Iff.rfl

/-- Existence of a finite `IsPeterssonOrthonormalBasis` of `cuspFormCharSpace k χ`. -/
theorem exists_isPeterssonOrthonormalBasis (N : ℕ) [NeZero N] (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℂ (cuspFormCharSpace (N := N) k χ)),
      IsPeterssonOrthonormalBasis B := by
  obtain ⟨I, b, hfin, hdiag, hoff, -⟩ :=
    HeckeRing.GL2.exists_peterssonOrthonormalBasis_eigenformAwayFromLevel (N := N) (k := k) (χ := χ)
  let e := @Finite.equivFin I hfin
  refine ⟨Nat.card I, b.reindex e, fun i j ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  by_cases hij : i = j; · subst hij; simp [hdiag]
  · simp [hij, hoff _ _ (e.symm.injective.ne hij)]

/-- Non-degenerate intended-domain witness ($N = 1$, $k = 12$): `cuspFormCharSpace 12 1` admits a
nonempty ($d \ge 1$) `IsPeterssonOrthonormalBasis` under standard Lean axioms. -/
theorem exists_isPeterssonOrthonormalBasis_levelOne_twelve_pos :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) ℂ (cuspFormCharSpace (N := 1) 12 1)),
      0 < d ∧ IsPeterssonOrthonormalBasis B := by
  obtain ⟨d, B, hB⟩ := exists_isPeterssonOrthonormalBasis 1 12 1
  refine ⟨d, B, Nat.pos_of_ne_zero fun hd0 ↦ ?_, hB⟩
  subst hd0
  have hdim := CuspForm.dimension_level_one 12 (by decide)
  have hnt : Nontrivial (CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hdim]; decide)
  obtain ⟨f, hf0⟩ := exists_ne (0 : CuspForm 𝒮ℒ 12)
  let g : CuspForm ((Gamma1 1).map (mapGL ℝ)) 12 := (TauCeti.cuspFormGamma1OneEquiv 12).symm f
  have hg_mem : g ∈ cuspFormCharSpace (N := 1) 12 1 := by
    rw [mem_cuspFormCharSpace_iff_nebentypus]
    intro γ
    have hγ1 : (γ : SL(2, ℤ)) ∈ Gamma1 1 := by rw [mem_Gamma1_iff_dvd_lowerRow]; simp
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact SlashInvariantFormClass.SL_slash_eq g _ hγ1
  have hsub : Subsingleton (cuspFormCharSpace (N := 1) 12 1) := B.repr.toEquiv.subsingleton
  have hg0 : g = 0 := congrArg Subtype.val (hsub.elim ⟨g, hg_mem⟩ 0)
  exact hf0 ((TauCeti.cuspFormGamma1OneEquiv 12).symm.injective (hg0.trans (map_zero _).symm))

/-- Basis-independence of $\sum_i \overline{a_m(B_i)}\,a_n(B_i)$ across orthonormal bases. -/
theorem sum_qExpansion_eq_of_isPeterssonOrthonormalBasis {N : ℕ} [NeZero N] {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (B : Module.Basis ι ℂ (cuspFormCharSpace (N := N) k χ))
    (B' : Module.Basis ι' ℂ (cuspFormCharSpace (N := N) k χ))
    (hB : IsPeterssonOrthonormalBasis B) (hB' : IsPeterssonOrthonormalBasis B') (m n : ℕ) :
    (∑ i : ι, conj ((UpperHalfPlane.qExpansion 1 (B i).1).coeff m) *
        (UpperHalfPlane.qExpansion 1 (B i).1).coeff n) =
      ∑ j : ι', conj ((UpperHalfPlane.qExpansion 1 (B' j).1).coeff m) *
        (UpperHalfPlane.qExpansion 1 (B' j).1).coeff n := by
  classical
  let L : ℕ → cuspFormCharSpace (N := N) k χ →ₗ[ℂ] ℂ := fun r ↦
    { toFun := fun f ↦ (UpperHalfPlane.qExpansion 1 f.1).coeff r
      map_add' := fun f g ↦ by
        change (UpperHalfPlane.qExpansion 1 (f.1 + g.1)).coeff r = _
        rw [ModularForm.qExpansion_add zero_lt_one (TauCeti.one_mem_strictPeriods_Gamma1_map N),
          map_add]
      map_smul' := fun c f ↦ by
        change (UpperHalfPlane.qExpansion 1 (c • f.1)).coeff r = _
        rw [ModularForm.qExpansion_smul zero_lt_one (TauCeti.one_mem_strictPeriods_Gamma1_map N),
          map_smul, RingHom.id_apply] }
  let P := TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ (N := N) k χ
  have hPB : ∀ a b : ι, P (B a) (B b) = if a = b then 1 else 0 := fun a b ↦ by
    rw [TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply]; simpa using hB a b
  have hPB' : ∀ a b : ι', P (B' a) (B' b) = if a = b then 1 else 0 := fun a b ↦ by
    rw [TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply]; simpa using hB' a b
  have hrB : ∀ v (i : ι), B.repr v i = P (B i) v := fun v i ↦ by
    conv_rhs => rw [← B.sum_repr v, map_sum]; simp [map_smul, hPB]
  have hrB' : ∀ v (j : ι'), B'.repr v j = P (B' j) v := fun v j ↦ by
    conv_rhs => rw [← B'.sum_repr v, map_sum]; simp [map_smul, hPB']
  have hrel : ∀ i j, B.repr (B' j) i = conj (B'.repr (B i) j) := fun i j ↦ by
    rw [hrB, hrB', TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply,
      TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply,
      ← CuspForm.peterssonInnerCosets_conj_symm]
  have horth : ∀ j₁ j₂ : ι',
      (∑ i : ι, conj (B'.repr (B i) j₁) * B'.repr (B i) j₂) = if j₁ = j₂ then 1 else 0 :=
    fun j₁ j₂ ↦ by
      have h2 : (∑ x : ι, conj (B.repr (B' j₂) x) * B.repr (B' j₁) x) =
          if j₂ = j₁ then 1 else 0 := by
        have h := hPB' j₂ j₁; conv_lhs at h => rw [← B.sum_repr (B' j₁), map_sum]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h
        rw [map_smul, smul_eq_mul, mul_comm]; congr 1
        rw [hrB, TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply,
          CuspForm.peterssonInnerCosets_conj_symm]
        exact (TauCeti.CuspForm.peterssonInnerCosetsCharSpaceₛₗ_apply_apply _ _ (B' j₂) (B x)).symm
      calc (∑ i : ι, conj (B'.repr (B i) j₁) * B'.repr (B i) j₂)
          = ∑ x : ι, conj (B.repr (B' j₂) x) * B.repr (B' j₁) x := Finset.sum_congr rfl fun i _ ↦ by
            rw [← hrel i j₁, hrel i j₂, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
        _ = if j₁ = j₂ then 1 else 0 := by rw [h2]; by_cases hij : j₁ = j₂ <;> simp [hij, eq_comm]
  change (∑ i : ι, conj (L m (B i)) * L n (B i)) = ∑ j : ι', conj (L m (B' j)) * L n (B' j)
  have hex : ∀ i : ι, conj (L m (B i)) * L n (B i) = ∑ j₁ : ι', ∑ j₂ : ι',
      (conj (B'.repr (B i) j₁) * B'.repr (B i) j₂) * (conj (L m (B' j₁)) * L n (B' j₂)) :=
    fun i ↦ by
      conv_lhs => rw [← B'.sum_repr (B i), map_sum (L m), map_sum (L n), map_sum]
      simp_rw [map_smul, smul_eq_mul, map_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hex]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j₂ _ ↦ by rw [← Finset.sum_mul, horth j₁ j₂]]
  simp

/-! ### 2. Parity Sharpness for the Petersson Kloosterman–Bessel Identity -/

/-- **Sharpness of the parity hypothesis $\chi(-1) = (-1)^k$** for the Petersson trace identity. -/
theorem not_petersson_trace_without_parity :
    ∃ (N k : ℕ) (inst : NeZero N) (χ : (ZMod N)ˣ →* ℂˣ) (d : ℕ)
      (B : Module.Basis (Fin d) ℂ (cuspFormCharSpace (N := N) (k : ℤ) χ)),
      3 ≤ k ∧ @IsPeterssonOrthonormalBasis N inst (k : ℤ) χ (Fin d) B ∧
        ((Nat.factorial (k - 2) : ℂ) / (4 * (Real.pi : ℂ)) ^ (k - 1)) *
          ((centerAdjoinedIndex (Gamma1 N) : ℂ) / (centerAdjoinedIndex (Gamma0 N) : ℂ)) *
          ∑ i : Fin d, (conj ((UpperHalfPlane.qExpansion 1 (B i).1).coeff 1) /
              (((1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) *
            ((UpperHalfPlane.qExpansion 1 (B i).1).coeff 1 /
              (((1 : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) ≠
        (1 : ℂ) + 2 * (Real.pi : ℂ) * I ^ (-(k : ℤ)) *
          ∑' c : ℕ, peterssonKloostermanTerm k (MulChar.ofUnitHom χ) 1 1 c := by
  let χ₀ : (ZMod 3)ˣ →* ℤˣ :=
    { toFun := fun u ↦ if u = 1 then 1 else -1, map_one' := by decide, map_mul' := by decide }
  let χ : (ZMod 3)ˣ →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ₀
  obtain ⟨d, B, hB⟩ := exists_isPeterssonOrthonormalBasis 3 4 χ
  refine ⟨3, 4, inferInstance, χ, d, B, by decide, hB, ?_⟩
  have h0 : ∀ i : Fin d, (B i).1 = 0 := fun i ↦
    (Submodule.mem_bot ℂ).mp (cuspFormCharSpace_three_four_oddChar_eq_bot ▸ (B i).2)
  have hlhs : ∑ i : Fin d, (conj ((UpperHalfPlane.qExpansion 1 (B i).1).coeff 1) /
        (((1 : ℝ) ^ (((((4 : ℕ) : ℝ)) - 1) / 2) : ℝ) : ℂ)) *
      ((UpperHalfPlane.qExpansion 1 (B i).1).coeff 1 /
        (((1 : ℝ) ^ (((((4 : ℕ) : ℝ)) - 1) / 2) : ℝ) : ℂ)) = 0 := by
    simp only [h0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero, zero_div, zero_mul,
      Finset.sum_const_zero]
  rw [hlhs, mul_zero]; have hχ₀_odd : ∀ w : (ZMod 3)ˣ, χ₀⁻¹ (-w) = -χ₀⁻¹ w := by decide
  have hterm_re : ∀ c : ℕ, (peterssonKloostermanTerm 4 (MulChar.ofUnitHom χ) 1 1 c).re = 0 :=
    fun c ↦ by
      rcases c with _ | k; · simp [peterssonKloostermanTerm_def]
      · rw [peterssonKloostermanTerm_def]
        suffices hS : (nebentypusKloostermanSum (MulChar.ofUnitHom χ) ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ)
            (k + 1)).re = 0 by
          rw [div_eq_mul_inv, mul_assoc, ← Complex.ofReal_natCast (k + 1), ← Complex.ofReal_inv,
            ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            sub_zero, hS, zero_mul]
        dsimp [nebentypusKloostermanSum]; split_ifs with hdvd
        · simp only [Int.cast_one, one_mul]
          set S := ∑ x : (ZMod (k + 1))ˣ, (MulChar.ofUnitHom χ)⁻¹
            (Units.map (ZMod.castHom hdvd (ZMod 3)).toMonoidHom x) *
            ZMod.stdExpChar (k + 1) (↑x⁻¹ + (x : ZMod (k + 1)))
          have hconj : conj S = -S := by
            dsimp [S]; rw [map_sum, ← Finset.sum_neg_distrib]
            refine Fintype.sum_equiv (Equiv.neg (ZMod (k + 1))ˣ) _ _ fun x ↦ ?_; rw [map_mul]
            let u := Units.map (ZMod.castHom hdvd (ZMod 3)).toMonoidHom x
            have hun : Units.map (ZMod.castHom hdvd (ZMod 3)).toMonoidHom
                ((Equiv.neg (ZMod (k + 1))ˣ) x) = -u := by ext; simp [u]
            have hch : conj ((MulChar.ofUnitHom χ)⁻¹ (u : ZMod 3)) =
                -(MulChar.ofUnitHom χ)⁻¹ ((-u : (ZMod 3)ˣ) : ZMod 3) := by
              rw [← MulChar.ofUnitHom_inv, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
              change conj (((χ₀⁻¹ u : ℤˣ) : ℤ) : ℂ) = -(((χ₀⁻¹ (-u) : ℤˣ) : ℤ) : ℂ)
              rw [hχ₀_odd u, Units.val_neg, Int.cast_neg, ← Complex.ofReal_intCast,
                Complex.conj_ofReal]; ring
            have hex : conj (ZMod.stdExpChar (k + 1) (↑x⁻¹ + (x : ZMod (k + 1)))) =
                ZMod.stdExpChar (k + 1) (↑((Equiv.neg (ZMod (k + 1))ˣ) x)⁻¹ +
                  (((Equiv.neg (ZMod (k + 1))ˣ) x : (ZMod (k + 1))ˣ) : ZMod (k + 1))) := by
              change star (ZMod.stdExpChar (k + 1) _) = _; rw [ZMod.star_stdExpChar]; congr 1
              simp only [Equiv.neg_apply, inv_neg, Units.val_neg, neg_add_rev, add_comm]
            change conj ((MulChar.ofUnitHom χ)⁻¹ (u : ZMod 3)) * _ =
              -((MulChar.ofUnitHom χ)⁻¹ (Units.map (ZMod.castHom hdvd (ZMod 3)).toMonoidHom
                ((Equiv.neg (ZMod (k + 1))ˣ) x) : ZMod 3) * _)
            rw [hun, hch, hex, neg_mul]
          have hre := congrArg Complex.re hconj; simp only [conj_re, neg_re] at hre
          change S.re = 0; linarith
        · simp
  have htsum_re : (∑' c : ℕ, peterssonKloostermanTerm 4 (MulChar.ofUnitHom χ) 1 1 c).re = 0 := by
    rw [Complex.re_tsum
      (summable_norm_peterssonKloostermanTerm (by decide) χ le_rfl le_rfl).of_norm]
    simp only [hterm_re, tsum_zero]
  have hi4 : I ^ (-((4 : ℕ) : ℤ)) = 1 := by
    rw [show -((4 : ℕ) : ℤ) = -(4 : ℤ) from rfl, _root_.zpow_neg,
      show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, I_pow_four, inv_one]
  intro heq; have hre := congrArg Complex.re heq
  rw [hi4, mul_one, add_re, one_re, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htsum_re] at hre
  norm_num at hre

/-! ### 3. Kuznetsov Spectral Test Functions and $J$/$K$-Bessel Transforms -/

/-- **Kuznetsov spectral test function**: even holomorphic on $|\mathrm{Im}(s)| < 1/2 + \delta$
with $(1 + |\mathrm{Re}(s)|)^{-(2 + \delta)}$ decay on $|\mathrm{Im}(s)| \le 1/2 + \delta / 2$. -/
def IsKuznetsovTestFunction (h : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, h (-s) = h s) ∧ ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ h {s : ℂ | |s.im| < 1 / 2 + δ} ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.im| ≤ 1 / 2 + δ / 2 → ‖h s‖ ≤ C * (1 + |s.re|) ^ (-(2 + δ))

@[simp, grind =]
theorem isKuznetsovTestFunction_iff (h : ℂ → ℂ) : IsKuznetsovTestFunction h ↔
    (∀ s : ℂ, h (-s) = h s) ∧ ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ h {s : ℂ | |s.im| < 1 / 2 + δ} ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.im| ≤ 1 / 2 + δ / 2 →
        ‖h s‖ ≤ C * (1 + |s.re|) ^ (-(2 + δ)) := Iff.rfl

/-- Canonical Gaussian witness $h(s) = e^{-s^2}$ satisfies `IsKuznetsovTestFunction`. -/
theorem isKuznetsovTestFunction_exp_neg_sq :
    IsKuznetsovTestFunction (fun s : ℂ ↦ Complex.exp (-(s ^ 2))) := by
  refine ⟨fun s ↦ by simp, 1, one_pos,
    (Complex.differentiable_exp.comp ((differentiable_id.pow 2).neg)).differentiableOn,
    125 * Real.exp 1, by positivity, fun s hs ↦ ?_⟩
  have hre : (-(s ^ 2)).re ≤ 1 - |s.re| ^ 2 := by
    have hsq : s ^ 2 = ((s.re ^ 2 - s.im ^ 2 : ℝ) : ℂ) + ((2 * s.re * s.im : ℝ) : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im s]
      push_cast; ring_nf; rw [I_sq]; ring
    have him_sq : s.im ^ 2 ≤ 1 := by have h2 := abs_le.mp (by linarith : |s.im| ≤ 1); nlinarith
    rw [hsq]; simp only [neg_add_rev, add_re, neg_re, mul_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, neg_zero, zero_add, sq_abs]; linarith
  have hpoly : (1 + |s.re|) ^ 3 ≤ 125 * Real.exp (|s.re| ^ 2) := by
    by_cases hr : |s.re| ≤ 4
    · have h1 : (1 + |s.re|) ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith [le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 125)
        (Real.one_le_exp (sq_nonneg |s.re|))]
    · push Not at hr
      calc (1 + |s.re|) ^ 3 ≤ (Real.exp |s.re|) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |s.re|]) 3
        _ = Real.exp (3 * |s.re|) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ 125 * Real.exp (|s.re| ^ 2) := (Real.exp_le_exp.mpr (by nlinarith)).trans
            (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have hp : 0 < (1 + |s.re|) ^ 3 := by positivity
  rw [Complex.norm_exp, show -(2 + (1 : ℝ)) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_ofNat]
  calc Real.exp (-(s ^ 2)).re ≤ Real.exp (1 - |s.re| ^ 2) := Real.exp_le_exp.mpr hre
    _ = Real.exp 1 / Real.exp (|s.re| ^ 2) := Real.exp_sub 1 (|s.re| ^ 2)
    _ ≤ 125 * Real.exp 1 * ((1 + |s.re|) ^ 3)⁻¹ := by
        rw [div_le_iff₀ (Real.exp_pos _), mul_right_comm]
        calc Real.exp 1 = Real.exp 1 * (1 + |s.re|) ^ 3 * ((1 + |s.re|) ^ 3)⁻¹ := by
              field_simp [hp.ne']
          _ ≤ Real.exp 1 * (125 * Real.exp (|s.re| ^ 2)) * ((1 + |s.re|) ^ 3)⁻¹ := by gcongr
          _ = 125 * Real.exp 1 * Real.exp (|s.re| ^ 2) * ((1 + |s.re|) ^ 3)⁻¹ := by ring

/-- **Kuznetsov Plancherel diagonal integral**
$\frac{1}{\pi^2}\int_{\mathbb{R}} r\tanh(\pi r)h(r)dr$. -/
def kuznetsovDeltaWeight (h : ℂ → ℂ) : ℂ :=
  (1 / (Real.pi : ℂ) ^ 2) * ∫ r : ℝ, (r : ℂ) * (Real.tanh (Real.pi * r) : ℂ) * h (r : ℂ)

theorem kuznetsovDeltaWeight_def (h : ℂ → ℂ) : kuznetsovDeltaWeight h =
    (1 / (Real.pi : ℂ) ^ 2) * ∫ r : ℝ, (r : ℂ) * (Real.tanh (Real.pi * r) : ℂ) * h (r : ℂ) := rfl

/-- Absolute integrability of the Plancherel diagonal integrand for `IsKuznetsovTestFunction`. -/
theorem integrable_kuznetsovDeltaWeight {h : ℂ → ℂ} (hh : IsKuznetsovTestFunction h) :
    Integrable (fun r : ℝ ↦ (r : ℂ) * (Real.tanh (Real.pi * r) : ℂ) * h (r : ℂ)) volume := by
  obtain ⟨_, δ, hδ, hdiff, C, hC, hbd⟩ := hh
  have hc_h : Continuous fun r : ℝ ↦ h (r : ℂ) := hdiff.continuousOn.comp_continuous
    Complex.continuous_ofReal fun r ↦ by
      simp only [one_div, mem_ofPred_eq, ofReal_im, abs_zero]; positivity
  have h1 : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-(1 + δ))) (Ioi 0) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith : -(1 + δ) < -1)
      (by norm_num : (-1 : ℝ) < 0)).congr_fun (fun r _ ↦ by ring_nf) measurableSet_Ioi
  have hneg : IntegrableOn (fun r : ℝ ↦ (1 + |r|) ^ (-(1 + δ))) (Iio 0) volume := by
    have hn := h1.comp_neg; rw [Set.neg_Ioi, neg_zero] at hn
    exact hn.congr_fun (fun r hr ↦ by simp [abs_of_neg (mem_Iio.mp hr)]) measurableSet_Iio
  have hev : Integrable (fun r : ℝ ↦ (1 + |r|) ^ (-(1 + δ))) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hneg.congr_set_ae Iio_ae_eq_Iic.symm,
      h1.congr_fun (fun r hr ↦ by simp [abs_of_pos hr]) measurableSet_Ioi⟩
  have htc : Continuous fun r : ℝ ↦ Real.tanh (Real.pi * r) := by
    have hq : Continuous fun r : ℝ ↦ Real.sinh (Real.pi * r) / Real.cosh (Real.pi * r) :=
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        fun _ ↦ (Real.cosh_pos _).ne'
    simpa only [Real.tanh_eq_sinh_div_cosh] using hq
  refine (hev.const_mul C).mono' ((Complex.continuous_ofReal.mul
    (Complex.continuous_ofReal.comp htc)).mul hc_h).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  have htl : |Real.tanh (Real.pi * r)| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
      div_le_one (Real.cosh_pos _), abs_le]
    exact ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (Real.pi * r)],
      by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * r))]⟩
  have hhr : ‖h (r : ℂ)‖ ≤ C * (1 + |r|) ^ (-(2 + δ)) := by
    simpa only [ofReal_re] using hbd (r : ℂ)
      (by simp only [ofReal_im, abs_zero, one_div]; positivity)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |r| * |Real.tanh (Real.pi * r)| * ‖h (r : ℂ)‖
      ≤ (1 + |r|) ^ (1 : ℝ) * 1 * (C * (1 + |r|) ^ (-(2 + δ))) := mul_le_mul
        (mul_le_mul (by rw [Real.rpow_one]; linarith [abs_nonneg r]) htl (abs_nonneg _)
          (by positivity)) hhr (norm_nonneg _) (by positivity)
    _ = C * (1 + |r|) ^ (-(1 + δ)) := by
        rw [mul_one, mul_left_comm, ← Real.rpow_add (by positivity : 0 < 1 + |r|)]; ring_nf

/-- Same-sign **Kuznetsov $J$-Bessel transform**
$\frac{2 i}{\pi}\int_{\mathbb{R}} J_{2 i r}(x)\frac{r h(r)}{\cosh(\pi r)}dr$. -/
def kuznetsovPlusTransform (h : ℂ → ℂ) (x : ℝ) : ℂ := (2 * I / (Real.pi : ℂ)) * ∫ r : ℝ,
  Complex.besselJ (2 * I * (r : ℂ)) (x : ℂ) * ((r : ℂ) * h (r : ℂ) / (Real.cosh (Real.pi * r) : ℂ))

theorem kuznetsovPlusTransform_def (h : ℂ → ℂ) (x : ℝ) : kuznetsovPlusTransform h x =
    (2 * I / (Real.pi : ℂ)) * ∫ r : ℝ, Complex.besselJ (2 * I * (r : ℂ)) (x : ℂ) *
      ((r : ℂ) * h (r : ℂ) / (Real.cosh (Real.pi * r) : ℂ)) := rfl

/-- Opposite-sign **Kuznetsov $K$-Bessel transform**
$\frac{4}{\pi}\int_0^\infty K_{2 i r}(x)\sinh(\pi r)r h(r)dr$. -/
def kuznetsovMinusTransform (h : ℂ → ℂ) (x : ℝ) : ℂ := (4 / (Real.pi : ℂ)) * ∫ r in Ioi (0 : ℝ),
  (Real.besselKImag (2 * r) x : ℂ) * (Real.sinh (Real.pi * r) : ℂ) * (r : ℂ) * h (r : ℂ)

theorem kuznetsovMinusTransform_def (h : ℂ → ℂ) (x : ℝ) : kuznetsovMinusTransform h x =
    (4 / (Real.pi : ℂ)) * ∫ r in Ioi (0 : ℝ),
      (Real.besselKImag (2 * r) x : ℂ) * (Real.sinh (Real.pi * r) : ℂ) * (r : ℂ) * h (r : ℂ) := rfl

/-- Absolute integrability of the `kuznetsovMinusTransform` integrand for $h(s)=e^{-s^2}$,
$x>0$. -/
theorem integrableOn_kuznetsovMinusTransform_exp_neg_sq {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r : ℝ ↦ (Real.besselKImag (2 * r) x : ℂ) *
      (Real.sinh (Real.pi * r) : ℂ) * (r : ℂ) * Complex.exp (-((r : ℂ) ^ 2))) (Ioi 0) volume := by
  have hb : Continuous fun r : ℝ ↦ Real.besselKImag (2 * r) x :=
    continuous_iff_continuousAt.mpr fun r₀ ↦ by
      simpa only [Real.besselKImag_def] using continuousAt_of_dominated
        (F := fun r t ↦ Real.exp (-x * Real.cosh t) * Real.cos ((2 * r) * t))
        (bound := fun t ↦ Real.exp (-x * Real.cosh t))
        (Eventually.of_forall fun r ↦ ((Real.continuous_exp.comp (continuous_const.mul
          Real.continuous_cosh)).mul (Real.continuous_cos.comp (continuous_const.mul
            continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
        (by simpa [IntegrableOn] using Real.integrableOn_exp_neg_mul_cosh_mul_cos (r := 0) hx)
        (Eventually.of_forall fun t ↦ Continuous.continuousAt (continuous_const.mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const))))
  have hc : Continuous fun r : ℝ ↦ (Real.besselKImag (2 * r) x : ℂ) *
      (Real.sinh (Real.pi * r) : ℂ) * (r : ℂ) * Complex.exp (-((r : ℂ) ^ 2)) :=
    (((Complex.continuous_ofReal.comp hb).mul (Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).mul
        Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.pow 2).neg))
  let R₀ : ℝ := Real.pi + 2
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := R₀) (by dsimp [R₀]; positivity),
    integrableOn_union]
  refine ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    ((integrableOn_exp_neg_Ioi R₀).const_mul (Real.besselK 0 x)).mono'
      hc.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)⟩
  have hrp : 0 < r := lt_trans (by dsimp [R₀]; positivity) hr
  have hk0 : 0 ≤ Real.besselK 0 x :=
    (abs_nonneg (Real.besselKImag 0 x)).trans (Real.abs_besselKImag_le_besselK_zero 0 hx)
  have hsh : |Real.sinh (Real.pi * r)| ≤ Real.exp (Real.pi * r) := by
    have hexp_le : Real.exp (-(Real.pi * r)) ≤ Real.exp (Real.pi * r) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [Real.sinh_eq, abs_of_nonneg (by linarith), div_le_iff₀ two_pos]
    linarith [Real.exp_pos (-(Real.pi * r)), Real.exp_pos (Real.pi * r)]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Complex.norm_exp, show (-((r : ℂ) ^ 2)).re = -(r ^ 2) by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ofReal_re],
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrp]
  calc |Real.besselKImag (2 * r) x| * |Real.sinh (Real.pi * r)| * r * Real.exp (-(r ^ 2))
      ≤ Real.besselK 0 x * Real.exp (Real.pi * r) * Real.exp r * Real.exp (-(r ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (Real.abs_besselKImag_le_besselK_zero
          (2 * r) hx) hsh (abs_nonneg _) hk0) (by linarith [Real.add_one_le_exp r]) hrp.le
          (by positivity)) (Real.exp_pos _).le
    _ = Real.besselK 0 x * Real.exp (Real.pi * r + r - r ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.besselK 0 x * Real.exp (-r) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have : Real.pi + 2 < r := hr; nlinarith)) hk0

/-! ### 4. Holomorphic Voronoï–Hankel Transform, Dual Series Convergence, and Cusp Switching -/

/-- **Holomorphic weight-$k$ Voronoï–Hankel transform**
$2\pi i^k \int_0^\infty g(x)\,J_{k-1}(4\pi\sqrt{xy})\,dx$. -/
def voronoiBesselTransform (k : ℕ) (g : ℝ → ℂ) (y : ℝ) : ℂ := 2 * (Real.pi : ℂ) * I ^ k *
  ∫ x in Ioi (0 : ℝ), g x * (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt (x * y)) : ℂ)

theorem voronoiBesselTransform_def (k : ℕ) (g : ℝ → ℂ) (y : ℝ) : voronoiBesselTransform k g y =
    2 * (Real.pi : ℂ) * I ^ k * ∫ x in Ioi (0 : ℝ),
      g x * (Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt (x * y)) : ℂ) := rfl

private lemma voronoi_rpow_split {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 * Real.pi * Real.sqrt (x * y)) ^ α = (2 * Real.pi * Real.sqrt x) ^ α * y ^ (α / 2) := by
  rw [Real.sqrt_mul hx.le y, ← mul_assoc, Real.mul_rpow (by positivity) (Real.sqrt_nonneg y),
    Real.sqrt_eq_rpow y, ← Real.rpow_mul hy.le]; congr 2; ring

private lemma hasDerivAt_voronoiKernel (ν : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * Real.sqrt (u * y)) ^ (-ν) *
        Real.besselJ ν (4 * Real.pi * Real.sqrt (u * y)))
      (-(4 * Real.pi ^ 2 * y) * ((2 * Real.pi * Real.sqrt (x * y)) ^ (-(ν + 1)) *
        Real.besselJ (ν + 1) (4 * Real.pi * Real.sqrt (x * y)))) x := by
  have hw : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * Real.sqrt (u * y))
      (2 * Real.pi * Real.sqrt y / Real.sqrt x) x :=
    (((Real.hasDerivAt_sqrt (mul_pos hx hy).ne').comp x
      ((hasDerivAt_id x).mul_const y)).const_mul (4 * Real.pi)).congr_deriv (by
        rw [Real.sqrt_mul hx.le y]
        field_simp [hx.ne', hy.ne', (Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne']
        rw [Real.sq_sqrt hy.le]; ring)
  rw [show (fun u : ℝ ↦ (2 * Real.pi * Real.sqrt (u * y)) ^ (-ν) *
      Real.besselJ ν (4 * Real.pi * Real.sqrt (u * y))) =
    ((fun w : ℝ ↦ (w / 2) ^ (-ν) * Real.besselJ ν w) ∘ fun u : ℝ ↦ 4 * Real.pi * Real.sqrt (u * y))
    by ext u; dsimp; congr 2; ring]
  refine ((Real.hasDerivAt_rpow_neg_mul_besselJ ν (by positivity)).comp x hw).congr_deriv ?_
  rw [show 4 * Real.pi * Real.sqrt (x * y) / 2 = 2 * Real.pi * Real.sqrt (x * y) by ring,
    show -(ν + 1) = -ν - 1 by ring, Real.rpow_sub (by positivity), Real.rpow_one,
    Real.sqrt_mul hx.le y]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne', Real.pi_ne_zero]
  rw [Real.sq_sqrt hy.le]; ring

private lemma voronoi_ibp_iter {a' a b b' y : ℝ}
    (ha' : 0 < a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hy : 0 < y) :
    ∀ (M : ℕ) (μ : ℤ) (F : ℝ → ℂ), ContDiff ℝ ∞ F → (∀ x : ℝ, x < a ∨ b < x → F x = 0) →
      (∫ x in a'..b', F x * (((2 * Real.pi * Real.sqrt (x * y)) ^ (-(μ : ℝ)) *
          Real.besselJ (μ : ℝ) (4 * Real.pi * Real.sqrt (x * y)) : ℝ) : ℂ)) =
        ((4 * Real.pi ^ 2 * y : ℝ) : ℂ) ^ (-(M : ℤ)) * ∫ x in a'..b', (deriv^[M] F x) *
          (((2 * Real.pi * Real.sqrt (x * y)) ^ (-(((μ - (M : ℤ) : ℤ) : ℝ))) *
            Real.besselJ ((μ - (M : ℤ) : ℤ) : ℝ) (4 * Real.pi * Real.sqrt (x * y)) : ℝ) : ℂ)
  | 0, _, _, _, _ => by simp
  | M + 1, μ, F, hF, hsupp => by
    have ha'b' : a' ≤ b' := by linarith
    have hF' : ContDiff ℝ ∞ (deriv F) :=
      contDiffOn_univ.mp ((contDiffOn_univ.mpr hF).deriv_of_isOpen isOpen_univ (by simp))
    have hFs : ∀ x : ℝ, x < a ∨ b < x → deriv F x = 0 := fun x hx ↦ by
      have hev : F =ᶠ[𝓝 x] 0 := by
        rcases hx with hxa | hbx
        · filter_upwards [isOpen_Iio.mem_nhds hxa] with t ht; exact hsupp t (Or.inl ht)
        · filter_upwards [isOpen_Ioi.mem_nhds hbx] with t ht; exact hsupp t (Or.inr ht)
      simpa using hev.deriv_eq
    let K : ℤ → ℝ → ℂ := fun m u ↦ (((2 * Real.pi * Real.sqrt (u * y)) ^ (-(m : ℝ)) *
      Real.besselJ (m : ℝ) (4 * Real.pi * Real.sqrt (u * y)) : ℝ) : ℂ)
    have hKc : ∀ m : ℤ, ContinuousOn (K m) (uIcc a' b') := fun m ↦ by
      rw [Set.uIcc_of_le ha'b']
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_)
      · exact ContinuousOn.rpow_const (continuousOn_const.mul (Real.continuous_sqrt.comp
          (continuous_id.mul continuous_const)).continuousOn) fun u hu ↦ Or.inl (mul_pos
          (by positivity) (Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le ha' hu.1) hy))).ne'
      · exact (Real.continuous_besselJ_int m).comp_continuousOn (continuousOn_const.mul
          (Real.continuous_sqrt.comp (continuous_id.mul continuous_const)).continuousOn)
    let Cy : ℂ := ((4 * Real.pi ^ 2 * y : ℝ) : ℂ)
    have hCy : Cy ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hi1 : IntervalIntegrable (fun u ↦ deriv F u * K (μ - 1) u) volume a' b' :=
      (hF'.continuous.continuousOn.mul (hKc (μ - 1))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u ↦ Cy * (F u * K μ u)) volume a' b' :=
      (continuousOn_const.mul (hF.continuous.continuousOn.mul (hKc μ))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
      have hKr := hasDerivAt_voronoiKernel ((μ - 1 : ℤ) : ℝ)
        (lt_of_lt_of_le ha' (Set.uIcc_of_le ha'b' ▸ hu).1) hy
      rw [show ((μ - 1 : ℤ) : ℝ) + 1 = (μ : ℝ) by push_cast; ring] at hKr
      have hKu : HasDerivAt (K (μ - 1)) (-Cy * K μ u) u :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hKr).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (Complex.ofRealCLM_apply _).symm)).congr_deriv (by
            rw [Complex.ofRealCLM_apply]; dsimp [Cy, K]; push_cast; ring)
      exact ((hF.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul hKu).congr_deriv (by ring))
      (hi1.sub hi2)
    change _ = F b' * K (μ - 1) b' - F a' * K (μ - 1) a' at hftc
    rw [hsupp a' (Or.inl ha'a), hsupp b' (Or.inr hbb'), zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have h1 : (∫ x in a'..b', F x * K μ x) = Cy⁻¹ * ∫ x in a'..b', deriv F x * K (μ - 1) x := by
      have hm : Cy * (∫ x in a'..b', F x * K μ x) = ∫ x in a'..b', deriv F x * K (μ - 1) x := by
        linear_combination -hftc
      rw [← hm, inv_mul_cancel_left₀ hCy]
    change (∫ x in a'..b', F x * K μ x) = _
    rw [h1, voronoi_ibp_iter ha' ha'a hab hbb' hy M (μ - 1) (deriv F) hF' hFs,
      Function.iterate_succ_apply, show μ - 1 - (M : ℤ) = μ - ((M + 1 : ℕ) : ℤ) by omega,
      show -((M + 1 : ℕ) : ℤ) = -(1 : ℤ) + -(M : ℤ) by omega, zpow_add₀ hCy,
      _root_.zpow_neg_one, mul_assoc]
    dsimp [Cy]; rw [mul_assoc 4 (Real.pi ^ 2) y, ← mul_assoc]

/-- **Rapid decay of the holomorphic Voronoï–Hankel transform**: $\|V_k(g)(y)\| \le C\,y^{-M}$. -/
theorem voronoiBesselTransform_rapid_decay (k : ℕ) {g : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ x : ℝ, x ≤ a ∨ b ≤ x → g x = 0) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → ‖voronoiBesselTransform k g y‖ ≤ C * y ^ (-(M : ℝ)) := by
  let a' := a / 2; let b' := b + 1
  have ha' : 0 < a' := by dsimp [a']; positivity
  have ha'a : a' < a := by dsimp [a']; linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have ha'b' : a' ≤ b' := by linarith
  let F : ℝ → ℂ := fun x ↦ g x * (((2 * Real.pi * Real.sqrt (max a' x)) ^ ((k : ℝ) - 1) : ℝ) : ℂ)
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x₀ ↦ by
    by_cases hx₀ : x₀ < a
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Iio.mem_nhds hx₀] with x hx; simp [F, hsupp x (Or.inl hx.le)])
    · push Not at hx₀; have hp : a' < x₀ := lt_of_lt_of_le ha'a hx₀
      have hsq : ContDiffAt ℝ ∞ (fun x : ℝ ↦ (2 * Real.pi * Real.sqrt x) ^ ((k : ℝ) - 1)) x₀ :=
        (contDiffAt_const.mul (Real.contDiffAt_sqrt (n := ∞)
          (lt_trans ha' hp).ne')).rpow_const_of_ne
          (mul_pos (by positivity) (Real.sqrt_pos.mpr (lt_trans ha' hp))).ne'
      refine (hg.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp
        x₀ hsq)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; dsimp [F]; rw [max_eq_right hx.le]
  have hF0 : ∀ x : ℝ, x < a ∨ b < x → F x = 0 := fun x hx ↦ by
    rcases hx with hxa | hbx
    · simp [F, hsupp x (Or.inl hxa.le)]
    · simp [F, hsupp x (Or.inr hbx.le)]
  let H := deriv^[2 * M] F
  have hit : ∀ n : ℕ, ContDiff ℝ ∞ (deriv^[n] F) := fun n ↦ by
    induction n with
    | zero => exact hFs
    | succ n ih =>
      rw [Function.iterate_succ']
      exact contDiffOn_univ.mp ((contDiffOn_univ.mpr ih).deriv_of_isOpen isOpen_univ (by simp))
  let μ : ℤ := (k : ℤ) - 1 - 2 * (M : ℤ)
  let Bfun : ℝ → ℝ := fun x ↦ ‖H x‖ * (2 * Real.pi * Real.sqrt x) ^ (-((μ : ℝ)))
  have hBc : ContinuousOn Bfun (Icc a' b') :=
    (continuous_norm.comp (hit (2 * M)).continuous).continuousOn.mul
      (ContinuousOn.rpow_const (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
        fun x hx ↦ Or.inl (mul_pos (by positivity)
          (Real.sqrt_pos.mpr (lt_of_lt_of_le ha' hx.1))).ne')
  obtain ⟨xm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha'b') hBc
  let Bm := max 1 (Bfun xm); have hba : 0 < b' - a' := by linarith
  let C := 2 * Real.pi * (4 * Real.pi ^ 2) ^ (-(2 * (M : ℤ))) * (b' - a') * Bm
  refine ⟨C, by dsimp [C, Bm]; positivity, fun y hy1 ↦ ?_⟩
  have hy : 0 < y := lt_of_lt_of_le one_pos hy1
  have hint_eq : (∫ x in Ioi (0 : ℝ), g x * (Real.besselJ ((k : ℝ) - 1)
        (4 * Real.pi * Real.sqrt (x * y)) : ℂ)) =
      ((y : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) * ∫ x in a'..b', F x *
        (((2 * Real.pi * Real.sqrt (x * y)) ^ (-(((k : ℤ) - 1 : ℤ) : ℝ)) *
          Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) (4 * Real.pi * Real.sqrt (x * y)) : ℝ) : ℂ) := by
    have hsplit : (∫ x in Ioi (0 : ℝ), g x * (Real.besselJ ((k : ℝ) - 1)
          (4 * Real.pi * Real.sqrt (x * y)) : ℂ)) =
        ∫ x in a'..b', g x * (Real.besselJ ((k : ℝ) - 1)
          (4 * Real.pi * Real.sqrt (x * y)) : ℂ) := by
      rw [intervalIntegral.integral_of_le ha'b']
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun x hx ↦ lt_of_lt_of_le ha' (mem_Ioc.mp hx).1.le)
        (Eventually.of_forall fun x ⟨_, hx_not⟩ ↦ by
          by_cases h1 : x ≤ a'; · simp [hsupp x (Or.inl (by linarith))]
          · push Not at h1
            have h2 : b' < x := by by_contra hle; push Not at hle; exact hx_not ⟨h1, hle⟩
            simp [hsupp x (Or.inr (by linarith))])
    rw [hsplit, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hxu ↦ ?_
    have hxm : x ∈ Icc a' b' := Set.uIcc_of_le ha'b' ▸ hxu
    have hxp : 0 < x := lt_of_lt_of_le ha' hxm.1
    dsimp only [F]
    rw [max_eq_right hxm.1, show (((k : ℤ) - 1 : ℤ) : ℝ) = (k : ℝ) - 1 by push_cast; ring]
    have hpow : y ^ (((k : ℝ) - 1) / 2) * (2 * Real.pi * Real.sqrt x) ^ ((k : ℝ) - 1) *
        (2 * Real.pi * Real.sqrt (x * y)) ^ (-((k : ℝ) - 1)) = 1 := by
      rw [voronoi_rpow_split hxp hy, show (-((k : ℝ) - 1)) / 2 = -(((k : ℝ) - 1) / 2) by ring]
      calc (y ^ (((k : ℝ) - 1) / 2) * (2 * Real.pi * Real.sqrt x) ^ ((k : ℝ) - 1)) *
            ((2 * Real.pi * Real.sqrt x) ^ (-((k : ℝ) - 1)) * y ^ (-(((k : ℝ) - 1) / 2)))
          = ((2 * Real.pi * Real.sqrt x) ^ ((k : ℝ) - 1) *
              (2 * Real.pi * Real.sqrt x) ^ (-((k : ℝ) - 1))) *
            (y ^ (((k : ℝ) - 1) / 2) * y ^ (-(((k : ℝ) - 1) / 2))) := by ring
        _ = 1 := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
              ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, mul_one]
    have hJ : (y ^ (((k : ℝ) - 1) / 2) * (2 * Real.pi * Real.sqrt x) ^ ((k : ℝ) - 1)) *
        ((2 * Real.pi * Real.sqrt (x * y)) ^ (-((k : ℝ) - 1)) *
          Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt (x * y))) =
        Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt (x * y)) := by
      linear_combination Real.besselJ ((k : ℝ) - 1) (4 * Real.pi * Real.sqrt (x * y)) * hpow
    have hJc := congrArg (fun r : ℝ ↦ g x * (r : ℂ)) hJ
    simp only [Complex.ofReal_mul] at hJc ⊢; linear_combination -hJc
  rw [voronoiBesselTransform_def, hint_eq,
    voronoi_ibp_iter ha' ha'a hab hbb' hy (2 * M) ((k : ℤ) - 1) F hFs hF0,
    show ((k : ℤ) - 1) - ((2 * M : ℕ) : ℤ) = μ by omega]
  have hint_norm : ‖∫ x in a'..b', (H x) * (((2 * Real.pi * Real.sqrt (x * y)) ^ (-(μ : ℝ)) *
      Real.besselJ (μ : ℝ) (4 * Real.pi * Real.sqrt (x * y)) : ℝ) : ℂ)‖ ≤
      (b' - a') * Bm * y ^ (-((μ : ℝ)) / 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Bm * y ^ (-((μ : ℝ)) / 2))
      fun x hxo ↦ ?_).trans (by rw [abs_of_nonneg hba.le]; ring_nf; exact le_rfl)
    have hxm : x ∈ Icc a' b' := Ioc_subset_Icc_self (by simpa [ha'b'] using hxo)
    have hxp : 0 < x := lt_of_lt_of_le ha' hxm.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), voronoi_rpow_split hxp hy]
    calc ‖H x‖ * (((2 * Real.pi * Real.sqrt x) ^ (-(μ : ℝ)) * y ^ (-((μ : ℝ)) / 2)) *
          |Real.besselJ (μ : ℝ) (4 * Real.pi * Real.sqrt (x * y))|)
        ≤ ‖H x‖ * (((2 * Real.pi * Real.sqrt x) ^ (-(μ : ℝ)) * y ^ (-((μ : ℝ)) / 2)) * 1) := by
          have := Real.abs_besselJ_int_le_one μ (4 * Real.pi * Real.sqrt (x * y)); gcongr
      _ = Bfun x * y ^ (-((μ : ℝ)) / 2) := by dsimp [Bfun]; ring
      _ ≤ Bm * y ^ (-((μ : ℝ)) / 2) := mul_le_mul_of_nonneg_right
          ((hmax hxm).trans (le_max_right 1 _)) (Real.rpow_nonneg hy.le _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy _), norm_zpow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    show (4 * Real.pi ^ 2 * y) ^ (-((2 * M : ℕ) : ℤ)) =
      (4 * Real.pi ^ 2) ^ (-(2 * (M : ℤ))) * y ^ (-((2 * (M : ℝ)))) by
      rw [mul_zpow, ← Real.rpow_intCast y]; push_cast; rfl]
  have hy_c : y ^ (((k : ℝ) - 1) / 2) * y ^ (-(2 * (M : ℝ))) * y ^ (-((μ : ℝ)) / 2) =
      y ^ (-(M : ℝ)) := by
    rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; dsimp [μ]; push_cast; ring
  calc 2 * Real.pi * (y ^ (((k : ℝ) - 1) / 2) * (((4 * Real.pi ^ 2) ^ (-(2 * (M : ℤ))) *
        y ^ (-(2 * (M : ℝ)))) * ‖∫ x in a'..b', (H x) * (((2 * Real.pi * Real.sqrt (x * y)) ^
          (-(μ : ℝ)) * Real.besselJ (μ : ℝ) (4 * Real.pi * Real.sqrt (x * y)) : ℝ) : ℂ)‖))
      ≤ 2 * Real.pi * (y ^ (((k : ℝ) - 1) / 2) * (((4 * Real.pi ^ 2) ^ (-(2 * (M : ℤ))) *
          y ^ (-(2 * (M : ℝ)))) * ((b' - a') * Bm * y ^ (-((μ : ℝ)) / 2)))) := by gcongr
    _ = C * y ^ (-(M : ℝ)) := by rw [← hy_c]; dsimp [C]; ring

/-- **Absolute convergence of the dual holomorphic Voronoï series** for all $k \in \mathbb{N}$
under standard Lean axioms (via Hecke's $O(n^{k/2})$ cusp-form bound and rapid Hankel decay). -/
theorem summable_norm_voronoiDualSeries {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {ψ : ℕ → ℂ} (hψ : ∀ n : ℕ, ‖ψ n‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ x : ℝ, x ≤ a ∨ b ≤ x → g x = 0) :
    Summable fun n : ℕ ↦ ‖if n = 0 then (0 : ℂ) else (UpperHalfPlane.qExpansion 1 f).coeff n *
      ψ n * voronoiBesselTransform k g ((n : ℝ) / c ^ 2)‖ := by
  have hbig := CuspFormClass.qExpansion_isBigO f
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hbig
  obtain ⟨C₁, hC₁, hcoeff_ev⟩ := hbig.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hcoeff_ev
  obtain ⟨N₁, hcoeff⟩ := hcoeff_ev
  obtain ⟨C₂, hC₂, hdec⟩ := voronoiBesselTransform_rapid_decay k ha hab hg hsupp (k + 2)
  let N₀ := max (Nat.ceil (c ^ 2) + 1) (N₁ + 1); rw [← summable_nat_add_iff N₀]
  let K := C₁ * C₂ * c ^ (2 * (k + 2))
  refine (((summable_nat_add_iff N₀).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
    K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  let n := m + N₀
  have hn1 : 1 ≤ n := by dsimp [n, N₀]; omega
  have hnN₁ : N₁ ≤ n := by dsimp [n, N₀]; omega
  have hn0 : n ≠ 0 := by omega
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnc : 1 ≤ (n : ℝ) / c ^ 2 := (one_le_div (pow_pos hc 2)).mpr
    ((Nat.le_ceil _).trans (by
      exact_mod_cast (by dsimp [n, N₀]; omega : Nat.ceil (c ^ 2) ≤ n)))
  simp only [show m + N₀ = n from rfl, hn0, ↓reduceIte, norm_mul]
  have hfn : ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ ≤ C₁ * (n : ℝ) ^ ((k : ℝ) / 2) := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _)] using hcoeff n hnN₁
  have hs : ((n : ℝ) / c ^ 2) ^ (-((k + 2 : ℕ) : ℝ)) =
      (n : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) * c ^ (2 * (k + 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hnp.le (inv_nonneg.mpr (pow_nonneg hc.le 2)),
      Real.inv_rpow (pow_nonneg hc.le 2), Real.rpow_neg (pow_nonneg hc.le 2), inv_inv,
      Real.rpow_natCast, ← pow_mul]
  have hp : (n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hnp, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hnp.le]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast; linarith
  calc ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ * ‖ψ n‖ *
        ‖voronoiBesselTransform k g ((n : ℝ) / c ^ 2)‖
      ≤ (C₁ * (n : ℝ) ^ ((k : ℝ) / 2)) * 1 *
          (C₂ * ((n : ℝ) / c ^ 2) ^ (-((k + 2 : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul hfn (hψ n) (norm_nonneg _) (by positivity))
          (hdec ((n : ℝ) / c ^ 2) hnc) (norm_nonneg _) (by positivity)
    _ = K * ((n : ℝ) ^ ((k : ℝ) / 2) * (n : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) := by
        rw [hs]; dsimp [K]; ring
    _ ≤ K * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- **Voronoï cusp-switching matrix**
$\begin{pmatrix} -\bar{a} & b \\ c & -a \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
def voronoiCuspMatrix (a abar b c : ℤ) (hdet : a * abar - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![-abar, b], ![c, -a]], by
    rw [Matrix.det_fin_two]; simp [Matrix.of_apply]; linarith⟩

/-- Membership $\gamma_{a, \bar{a}, b, c} \in \Gamma_0(N)$ whenever $(N : \mathbb{Z}) \mid c$. -/
theorem voronoiCuspMatrix_mem_gamma0 {N : ℕ} {a abar b c : ℤ}
    (hdet : a * abar - b * c = 1) (hdvd : (N : ℤ) ∣ c) :
    voronoiCuspMatrix a abar b c hdet ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd]; exact hdvd

/-- **Level-$N$ holomorphic Voronoï cusp-switching slash identity** under standard Lean axioms. -/
theorem slash_voronoiCuspMatrix_apply {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace (N := N) k χ)
    {a abar b c : ℤ} (hdet : a * abar - b * c = 1) (hc : 0 < c) (hdvd : (N : ℤ) ∣ c)
    {y : ℝ} (hy : 0 < y) :
    let γ := voronoiCuspMatrix a abar b c hdet
    let z₁ : ℍ := ⟨(((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + (y : ℂ) * I, by simp [hy]⟩
    let z₂ : ℍ :=
      ⟨((-(abar : ℝ) / (c : ℝ) : ℝ) : ℂ) + (((1 / ((c : ℝ) ^ 2 * y)) : ℝ) : ℂ) * I, by
        simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero, zero_add]
        exact div_pos one_pos (mul_pos (sq_pos_of_pos (Int.cast_pos.mpr hc)) hy)⟩
    (χ ((Gamma0Map N).toHomUnits ⟨γ, voronoiCuspMatrix_mem_gamma0 hdet hdvd⟩) : ℂ) * f z₁ =
      f z₂ * (I * (c : ℂ) * (y : ℂ)) ^ (-k) := by
  intro γ z₁ z₂
  have hcc : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hneb := congrFun ((mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hf
    ⟨γ, voronoiCuspMatrix_mem_gamma0 hdet hdvd⟩) z₁
  change ((⇑f) ∣[k] γ) z₁ = _ at hneb; rw [ModularForm.SL_slash_apply] at hneb
  have hden : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z₁ = I * (c : ℂ) * (y : ℂ) := by
    rw [ModularGroup.denom_apply]
    change (((γ 1 0 : ℤ) : ℝ) : ℂ) * (z₁ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = _
    rw [show (γ : SL(2, ℤ)) 1 0 = c from rfl, show (γ : SL(2, ℤ)) 1 1 = -a from rfl]
    dsimp [z₁]; push_cast; field_simp [hcc]; ring
  have hsmul : γ • z₁ = z₂ := by
    ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (((((γ : SL(2, ℤ)) 0 0 : ℤ) : ℝ) : ℂ) * (z₁ : ℂ) +
        ((((γ : SL(2, ℤ)) 0 1 : ℤ) : ℝ) : ℂ)) /
      (((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℝ) : ℂ) * (z₁ : ℂ) +
        ((((γ : SL(2, ℤ)) 1 1 : ℤ) : ℝ) : ℂ)) = _
    rw [show (γ : SL(2, ℤ)) 0 0 = -abar from rfl, show (γ : SL(2, ℤ)) 0 1 = b from rfl,
      show (γ : SL(2, ℤ)) 1 0 = c from rfl, show (γ : SL(2, ℤ)) 1 1 = -a from rfl]
    have hdc : (a : ℂ) * (abar : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
    have hicy : I * (c : ℂ) * (y : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hcc) hyc
    dsimp [z₁, z₂]; push_cast
    rw [show (c : ℂ) * ((a : ℂ) / (c : ℂ) + (y : ℂ) * I) + -(a : ℂ) = I * (c : ℂ) * (y : ℂ) by
      field_simp [hcc]; ring, div_eq_iff hicy]
    field_simp [hcc]; linear_combination -hdc - I_sq
  rw [hden, hsmul] at hneb; exact hneb.symm

end ModularForm

end
