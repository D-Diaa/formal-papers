module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.Newforms.Eigenform

import TauCeti.LinearAlgebra.Dual.FiniteAlgebra
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import TauCeti.NumberTheory.ModularForms.CharacterDecomp
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective

/-!
# Integral Full Cuspidal Hecke Algebras, Level Restriction, and Diamond Generators

Foundational theory (under standard Lean axioms) of the integral full cuspidal Hecke algebra
$\mathbb{T}_{\mathbb{Z}}(M, k) \subseteq \mathrm{End}_{\mathbb{C}}(S_k(\Gamma_1(M)))$:

1. **Integral full cuspidal Hecke algebra**: `HidaFamily.fullHeckeAlgebraInt M k`, generated over
   $\mathbb{Z}$ on $S_k(\Gamma_1(M))$ by all prime Hecke operators $T_q$ (including primes
   $q \mid M$) and all diamond operators $\langle u \rangle$
   ($u \in (\mathbb{Z}/M\mathbb{Z})^\times$), proved commutative at every weight $k$ and finitely
   generated as a $\mathbb{Z}$-module for $k \ge 2$ via the modular-symbols period pairing.
2. **Classical composite Hecke operators and algebraic integrality**:
   `HidaFamily.classicalHeckeTCusp M k n` assembled over prime factorizations inside
   `fullHeckeAlgebraInt M (k : ℤ)`, matching `heckeTCompositeGamma0 M n` on nebentypus character
   subspaces ($k \ge 1$), inducing the eigenvalue character `HidaFamily.eigenformRingHom`, and
   proving algebraic integrality over $\mathbb{Z}$ of all Hecke eigenvalues and normalized Fourier
   coefficients for $k \ge 2$.
3. **Level restriction and $1 + p\mathbb{Z}_p$ diamond generator**: the $\mathbb{Z}$-algebra
   restriction homomorphism `HidaFamily.levelSuccAlgHom p N r'` along the degeneracy embedding
   $V_1 : S_2(\Gamma_1(N p^{r'+1})) \hookrightarrow S_2(\Gamma_1(N p^{r'+2}))$ preserving all $T_n$,
   and the canonical diamond unit `HidaFamily.gammaUnit p N r'` of $p$-power order.

## Main declarations

- `HidaFamily.fullHeckeAlgebraInt`, `HidaFamily.moduleFinite_fullHeckeAlgebraInt`,
  `HidaFamily.instCommRingFullHeckeAlgebraInt`.
- `HidaFamily.classicalHeckePrimePow`, `HidaFamily.classicalHeckeTCusp`,
  `HidaFamily.classicalHeckeTCusp_mem_fullHeckeAlgebraInt`,
  `HidaFamily.classicalHeckeTCusp_apply_of_mem_cuspFormCharSpace`,
  `HidaFamily.classicalHeckeTCusp_eigenform`.
- `HidaFamily.eigenformRingHom`, `HidaFamily.isIntegral_eigenvalue`,
  `HidaFamily.isIntegral_qExpansion_coeff`.
- `HidaFamily.levelSuccAlgHom`, `HidaFamily.levelSuccAlgHom_classicalHeckeTCusp`,
  `HidaFamily.gammaUnit`, `HidaFamily.unitsMap_gammaUnit`, `HidaFamily.gammaUnit_pow_eq_one`.
-/

@[expose] public section

open CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped HeckeCosetModule MatrixGroups ModularForm

namespace HidaFamily

/-! ### Integral full cuspidal Hecke algebra -/

section FullHeckeAlgebraInt

/-- Generating set of `fullHeckeAlgebraInt M k`: all prime Hecke operators $T_q$ ($q$ prime,
including primes dividing $M$) and all diamond operators $\langle u \rangle$
($u \in (\mathbb{Z}/M\mathbb{Z})^\times$) on $S_k(\Gamma_1(M))$. -/
noncomputable def fullHeckeGenerators (M : ℕ) [NeZero M] (k : ℤ) :
    Set (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) :=
  Set.range (fun q : {q : ℕ // q.Prime} ↦ @heckeTCuspNat M _ k q.1 ⟨q.2.ne_zero⟩) ∪
    Set.range (diamondOpCusp k)

/-- Definitional unfolding of `fullHeckeGenerators`. -/
theorem fullHeckeGenerators_def (M : ℕ) [NeZero M] (k : ℤ) :
    fullHeckeGenerators M k =
      Set.range (fun q : {q : ℕ // q.Prime} ↦ @heckeTCuspNat M _ k q.1 ⟨q.2.ne_zero⟩) ∪
        Set.range (diamondOpCusp k) :=
  rfl

/-- The integral full cuspidal Hecke algebra $\mathbb{T}_{\mathbb{Z}}(M, k) \subseteq
\mathrm{End}_{\mathbb{C}}(S_k(\Gamma_1(M)))$ generated over $\mathbb{Z}$ by all prime Hecke
operators $T_q$ and all diamond operators $\langle u \rangle$. -/
noncomputable def fullHeckeAlgebraInt (M : ℕ) [NeZero M] (k : ℤ) :
    Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) :=
  Algebra.adjoin ℤ (fullHeckeGenerators M k)

/-- Definitional unfolding of `fullHeckeAlgebraInt`. -/
theorem fullHeckeAlgebraInt_def (M : ℕ) [NeZero M] (k : ℤ) :
    fullHeckeAlgebraInt M k = Algebra.adjoin ℤ (fullHeckeGenerators M k) := rfl

/-- Every prime Hecke operator $T_q$ ($q$ prime) belongs to `fullHeckeAlgebraInt M k`. -/
@[simp]
theorem heckeTCuspNat_mem_fullHeckeAlgebraInt (M : ℕ) [NeZero M] (k : ℤ)
    {q : ℕ} (hq : q.Prime) :
    @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩ ∈ fullHeckeAlgebraInt M k :=
  Algebra.subset_adjoin (Or.inl ⟨⟨q, hq⟩, rfl⟩)

/-- Every diamond operator $\langle u \rangle$ belongs to `fullHeckeAlgebraInt M k`. -/
@[simp]
theorem diamondOpCusp_mem_fullHeckeAlgebraInt (M : ℕ) [NeZero M] (k : ℤ) (u : (ZMod M)ˣ) :
    diamondOpCusp k u ∈ fullHeckeAlgebraInt M k :=
  Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)

/-- Universal containment characterization for `fullHeckeAlgebraInt M k`. -/
theorem fullHeckeAlgebraInt_le_iff (M : ℕ) [NeZero M] (k : ℤ)
    (A : Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))) :
    fullHeckeAlgebraInt M k ≤ A ↔
      (∀ (q : ℕ) (hq : q.Prime), @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩ ∈ A) ∧
        ∀ u : (ZMod M)ˣ, diamondOpCusp k u ∈ A := by
  rw [fullHeckeAlgebraInt_def, fullHeckeGenerators, Algebra.adjoin_le_iff, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]
  simp

/-- For integer weight $k \ge 2$, the integral full cuspidal Hecke algebra
`fullHeckeAlgebraInt M k` is a finitely generated $\mathbb{Z}$-module. -/
theorem moduleFinite_fullHeckeAlgebraInt (M : ℕ) [NeZero M] {k : ℤ} (hk : 2 ≤ k) :
    Module.Finite ℤ (fullHeckeAlgebraInt M k) := by
  let w := (k - 2).toNat
  have hw : k = (w : ℤ) + 2 := by omega
  let P := (ModularSymbols.periodMap ℤ (Gamma1 M) hw).restrictScalars ℤ
  let t : {q : ℕ // q.Prime} ⊕ (ZMod M)ˣ →
      Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :=
    Sum.elim (fun q ↦ @heckeTCuspNat M _ k q.1 ⟨q.2.ne_zero⟩) (diamondOpCusp k)
  let u : {q : ℕ // q.Prime} ⊕ (ZMod M)ˣ →
      Module.End ℤ (ModularSymbols ℤ (Gamma1 M) w) :=
    Sum.elim (fun q ↦ @ModularSymbols.heckeTSymbol ℤ _ w M _ q.1 ⟨q.2.ne_zero⟩)
      (ModularSymbols.diamondSymbol ℤ w M)
  have hP : Function.Injective P := ModularSymbols.periodMap_injective hw
  rw [fullHeckeAlgebraInt_def, fullHeckeGenerators, ← Set.Sum.elim_range]
  refine LinearMap.finite_adjoin_of_injective_pairing P hP t u fun i f x ↦ ?_
  cases i with
  | inl q =>
      simpa only [P, t, u, Sum.elim, LinearMap.restrictScalars_apply, LinearMap.comp_apply] using
        LinearMap.congr_fun
          (@ModularSymbols.periodMap_heckeTCuspNat ℤ _ _ k w M _ q.1 ⟨q.2.ne_zero⟩ hw f) x
  | inr d =>
      simpa only [P, t, u, Sum.elim, LinearMap.restrictScalars_apply, LinearMap.comp_apply] using
        LinearMap.congr_fun
          (ModularSymbols.periodMap_diamondOpCusp (R := ℤ) M d hw f) x

private lemma commute_heckeTCuspNat_prime (M : ℕ) [NeZero M] (k : ℤ)
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    (@heckeTCuspNat M _ k q₁ ⟨hq₁.ne_zero⟩) * (@heckeTCuspNat M _ k q₂ ⟨hq₂.ne_zero⟩) =
      (@heckeTCuspNat M _ k q₂ ⟨hq₂.ne_zero⟩) * (@heckeTCuspNat M _ k q₁ ⟨hq₁.ne_zero⟩) := by
  refine linearMap_ext_of_mem_cuspFormCharSpace fun χ f hf ↦ ?_
  let F : cuspFormCharSpace k χ := ⟨f, hf⟩
  have hcomm : heckeTGeneratorGamma0 M q₁ * heckeTGeneratorGamma0 M q₂ =
      heckeTGeneratorGamma0 M q₂ * heckeTGeneratorGamma0 M q₁ :=
    HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution M)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self M) _ _
  have hmap := congrArg (fun x ↦ (heckeRingHomCuspCharSpace k χ x F :
      CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) hcomm
  simpa only [map_mul, mul_apply_eq_comp,
    coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hq₁,
    coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hq₂, F] using hmap

private lemma commute_fullHeckeGenerators (M : ℕ) [NeZero M] (k : ℤ)
    {x y : Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)}
    (hx : x ∈ fullHeckeGenerators M k) (hy : y ∈ fullHeckeGenerators M k) :
    x * y = y * x := by
  rcases hx with ⟨⟨q₁, hq₁⟩, rfl⟩ | ⟨u₁, rfl⟩ <;>
    rcases hy with ⟨⟨q₂, hq₂⟩, rfl⟩ | ⟨u₂, rfl⟩
  · exact commute_heckeTCuspNat_prime M k hq₁ hq₂
  · have _ : NeZero q₁ := ⟨hq₁.ne_zero⟩
    exact (commute_heckeTCuspNat_diamondOpCusp k q₁ u₂).eq
  · have _ : NeZero q₂ := ⟨hq₂.ne_zero⟩
    exact (commute_heckeTCuspNat_diamondOpCusp k q₂ u₁).eq.symm
  · change diamondOpCusp k u₁ ∘ₗ diamondOpCusp k u₂ = diamondOpCusp k u₂ ∘ₗ diamondOpCusp k u₁
    rw [← diamondOpCusp_mul, ← diamondOpCusp_mul, mul_comm]

/-- The integral full cuspidal Hecke algebra `fullHeckeAlgebraInt M k` is commutative. -/
noncomputable instance instCommRingFullHeckeAlgebraInt (M : ℕ) [NeZero M] (k : ℤ) :
    CommRing (fullHeckeAlgebraInt M k) where
  __ := (inferInstance : Ring (fullHeckeAlgebraInt M k))
  mul_comm a b := Subtype.ext <| by
    have hcomm : ∀ x ∈ fullHeckeAlgebraInt M k, ∀ y ∈ fullHeckeAlgebraInt M k, x * y = y * x := by
      have hgen : ∀ x ∈ fullHeckeGenerators M k, ∀ y ∈ fullHeckeAlgebraInt M k, x * y = y * x := by
        intro x hx y hy
        induction hy using Algebra.adjoin_induction with
        | mem z hz => exact commute_fullHeckeGenerators M k hx hz
        | algebraMap r => exact (Algebra.commutes r x).symm
        | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
        | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      intro x hx y hy
      induction hx using Algebra.adjoin_induction with
      | mem z hz => exact hgen z hz y hy
      | algebraMap r => exact Algebra.commutes r y
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    exact hcomm a.1 a.2 b.1 b.2

end FullHeckeAlgebraInt

/-! ### Classical composite Hecke operators and algebraic integrality -/

section ClassicalCompositeHecke

/-- Prime-power Hecke operator blocks $T_{q^v}$ on $S_k(\Gamma_1(M))$ defined by the classical
two-step recurrence $T_{q^{r+2}} = T_q T_{q^{r+1}} - q^{k-1} \langle q \rangle T_{q^r}$ (with the
diamond term omitted when $\gcd(q, M) > 1$). -/
noncomputable def classicalHeckePrimePow (M : ℕ) [NeZero M] (k q : ℕ) :
    ℕ → Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
  | 0 => 1
  | 1 => if hq : q = 0 then 0 else @heckeTCuspNat M _ (k : ℤ) q ⟨hq⟩
  | r + 2 =>
      (if hq : q = 0 then 0 else @heckeTCuspNat M _ (k : ℤ) q ⟨hq⟩) *
          classicalHeckePrimePow M k q (r + 1) -
        (if hcop : q.Coprime M then
          ((q ^ (k - 1) : ℕ) : ℤ) • diamondOpCusp (k : ℤ) (ZMod.unitOfCoprime q hcop)
        else 0) * classicalHeckePrimePow M k q r

/-- The classical composite Hecke operator $T_n$ ($n \in \mathbb{N}$) on $S_k(\Gamma_1(M))$,
assembled over the prime factorization of $n$ from `classicalHeckePrimePow M k`. -/
noncomputable def classicalHeckeTCusp (M : ℕ) [NeZero M] (k n : ℕ) :
    Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) :=
  TauCeti.Nat.primePowerProd (classicalHeckePrimePow M k) n

/-- Definitional unfolding of `classicalHeckeTCusp`. -/
theorem classicalHeckeTCusp_def (M : ℕ) [NeZero M] (k n : ℕ) :
    classicalHeckeTCusp M k n = TauCeti.Nat.primePowerProd (classicalHeckePrimePow M k) n := rfl

@[simp, grind =]
theorem classicalHeckeTCusp_one (M : ℕ) [NeZero M] (k : ℕ) :
    classicalHeckeTCusp M k 1 = 1 :=
  TauCeti.Nat.primePowerProd_one (classicalHeckePrimePow M k)

/-- At a prime $q$, `classicalHeckeTCusp M k q` equals `heckeTCuspNat (k : ℤ) q`. -/
theorem classicalHeckeTCusp_prime (M : ℕ) [NeZero M] (k : ℕ) {q : ℕ} (hq : q.Prime) :
    classicalHeckeTCusp M k q = @heckeTCuspNat M _ (k : ℤ) q ⟨hq.ne_zero⟩ := by
  rw [classicalHeckeTCusp_def, TauCeti.Nat.primePowerProd_prime _ hq, classicalHeckePrimePow,
    dite_eq_right hq.ne_zero]

private lemma classicalHeckePrimePow_mem_fullHeckeAlgebraInt (M : ℕ) [NeZero M] (k : ℕ)
    {q : ℕ} (hq : q.Prime) (v : ℕ) :
    classicalHeckePrimePow M k q v ∈ fullHeckeAlgebraInt M (k : ℤ) := by
  induction v using Nat.twoStepInduction with
  | zero => exact (fullHeckeAlgebraInt M (k : ℤ)).one_mem
  | one =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero]
      exact heckeTCuspNat_mem_fullHeckeAlgebraInt M (k : ℤ) hq
  | more r ih₀ ih₁ =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero]
      refine (fullHeckeAlgebraInt M (k : ℤ)).sub_mem
        ((fullHeckeAlgebraInt M (k : ℤ)).mul_mem
          (heckeTCuspNat_mem_fullHeckeAlgebraInt M (k : ℤ) hq) ih₁) ?_
      split_ifs with hcop
      · exact (fullHeckeAlgebraInt M (k : ℤ)).mul_mem
          ((fullHeckeAlgebraInt M (k : ℤ)).smul_mem
            (diamondOpCusp_mem_fullHeckeAlgebraInt M (k : ℤ) _) _) ih₀
      · rw [zero_mul]; exact (fullHeckeAlgebraInt M (k : ℤ)).zero_mem

private lemma classicalHeckeTCusp_of_one_lt (M : ℕ) [NeZero M] (k : ℕ) {n : ℕ} (hlt : 1 < n) :
    n.minFac.Prime ∧ n / n.minFac ^ n.factorization n.minFac < n ∧
      classicalHeckeTCusp M k n =
        classicalHeckePrimePow M k n.minFac (n.factorization n.minFac) *
          classicalHeckeTCusp M k (n / n.minFac ^ n.factorization n.minFac) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans hlt).ne'
  have hq : n.minFac.Prime := Nat.minFac_prime hlt.ne'
  have hv : n.factorization n.minFac ≠ 0 :=
    (hq.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)).ne'
  refine ⟨hq, Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (Nat.one_lt_pow hv hq.one_lt), ?_⟩
  rw [classicalHeckeTCusp_def, TauCeti.Nat.primePowerProd_of_one_lt _ hlt,
    ← classicalHeckeTCusp_def]

/-- Every classical composite Hecke operator $T_n$ belongs to `fullHeckeAlgebraInt M (k : ℤ)`. -/
theorem classicalHeckeTCusp_mem_fullHeckeAlgebraInt (M : ℕ) [NeZero M] (k n : ℕ) :
    classicalHeckeTCusp M k n ∈ fullHeckeAlgebraInt M (k : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [classicalHeckeTCusp_def, TauCeti.Nat.primePowerProd_zero]
      exact (fullHeckeAlgebraInt M (k : ℤ)).one_mem
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with h1 | hlt
    · rw [← h1, classicalHeckeTCusp_one]
      exact (fullHeckeAlgebraInt M (k : ℤ)).one_mem
    obtain ⟨hq, hdiv_lt, hmul⟩ := classicalHeckeTCusp_of_one_lt M k hlt
    rw [hmul]
    exact (fullHeckeAlgebraInt M (k : ℤ)).mul_mem
      (classicalHeckePrimePow_mem_fullHeckeAlgebraInt M k hq _) (ih _ hdiv_lt)

private lemma classicalHeckePrimePow_apply_of_mem_cuspFormCharSpace {M k : ℕ} [NeZero M]
    (hk : 1 ≤ k) {χ : (ZMod M)ˣ →* ℂˣ} {q : ℕ} (hq : q.Prime) (v : ℕ)
    (F : cuspFormCharSpace (k : ℤ) χ) :
    classicalHeckePrimePow M k q v F.1 =
      (heckeRingHomCuspCharSpace (k : ℤ) χ (heckeTGeneratorRecGamma0 M q v) F).1 := by
  induction v using Nat.twoStepInduction generalizing F with
  | zero =>
      rw [classicalHeckePrimePow, heckeTGeneratorRecGamma0_zero, map_one]
      rfl
  | one =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero, heckeTGeneratorRecGamma0_one]
      exact (coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) χ hq F).symm
  | more r ih₀ ih₁ =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero]
      by_cases hcop : q.Coprime M
      · rw [dite_eq_left hcop,
          heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply (k : ℤ) χ hcop F r,
          Submodule.coe_sub, Submodule.coe_smul, LinearMap.sub_apply, mul_apply_eq_comp,
          mul_apply_eq_comp, LinearMap.smul_apply, ih₁ F, ih₀ F,
          coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) χ hq]
        congr 1
        rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) χ _
          (heckeRingHomCuspCharSpace (k : ℤ) χ (heckeTGeneratorRecGamma0 M q r) F).2,
          ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
        congr 1
        have hksub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hksub, zpow_natCast]
        push_cast
        ring
      · rw [dite_eq_right hcop, zero_mul, sub_zero, mul_apply_eq_comp, ih₁ F,
          heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime M hcop (r + 2),
          heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime M hcop (r + 1),
          show r + 2 = (r + 1) + 1 from rfl, pow_succ' (heckeTGeneratorGamma0 M q) (r + 1),
          map_mul, mul_apply_eq_comp,
          coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) χ hq]

/-- For weight $k \ge 1$, `classicalHeckeTCusp M k n` agrees on every nebentypus character subspace
`cuspFormCharSpace (k : ℤ) χ` with the action of `heckeTCompositeGamma0 M n`. -/
theorem classicalHeckeTCusp_apply_of_mem_cuspFormCharSpace {M k : ℕ} [NeZero M] (hk : 1 ≤ k)
    {χ : (ZMod M)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)}
    (hf : f ∈ cuspFormCharSpace (k : ℤ) χ) (n : ℕ) :
    classicalHeckeTCusp M k n f =
      (heckeRingHomCuspCharSpace (k : ℤ) χ (heckeTCompositeGamma0 M n) ⟨f, hf⟩).1 := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [classicalHeckeTCusp_def, TauCeti.Nat.primePowerProd_zero, heckeTCompositeGamma0_zero,
        map_one]
      rfl
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with h1 | hlt
    · rw [← h1, classicalHeckeTCusp_one, heckeTCompositeGamma0_one, map_one]
      rfl
    obtain ⟨hq, hdiv_lt, hmul⟩ := classicalHeckeTCusp_of_one_lt M k hlt
    rw [hmul, heckeTCompositeGamma0_of_one_lt M hlt, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp]
    let G := heckeRingHomCuspCharSpace (k : ℤ) χ
      (heckeTCompositeGamma0 M (n / n.minFac ^ n.factorization n.minFac)) ⟨f, hf⟩
    rw [ih _ hdiv_lt hf]
    exact classicalHeckePrimePow_apply_of_mem_cuspFormCharSpace hk hq _ G

/-- For weight $k \ge 1$ and any full Hecke eigenform $f \in S_k(\Gamma_1(M), \chi)$, every
positive-index operator `classicalHeckeTCusp M k n` acts on `f.toCuspForm` by `f.eigenvalue n`. -/
theorem classicalHeckeTCusp_eigenform {M k : ℕ} [NeZero M] (hk : 1 ≤ k)
    (f : Eigenform M (k : ℤ)) (n : ℕ+) :
    classicalHeckeTCusp M k n f.toCuspForm = f.eigenvalue n • f.toCuspForm := by
  rw [classicalHeckeTCusp_apply_of_mem_cuspFormCharSpace hk f.mem_charSpace n, f.isEigen n,
    Submodule.coe_smul]

/-- Every operator in `fullHeckeAlgebraInt M k` acts on any full Hecke eigenform $f$ by a complex
scalar. -/
theorem exists_smul_fullHeckeAlgebraInt {M : ℕ} [NeZero M] {k : ℤ}
    (f : Eigenform M k) (T : fullHeckeAlgebraInt M k) :
    ∃ c : ℂ, T.1 f.toCuspForm = c • f.toCuspForm := by
  let S : Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k)) :=
    { carrier := {A | ∃ c : ℂ, A f.toCuspForm = c • f.toCuspForm}
      mul_mem' := fun {A₁ A₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
        ⟨c₁ * c₂, by rw [mul_apply_eq_comp, hc₂, map_smul, hc₁, smul_smul, mul_comm c₂ c₁]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := fun {A₁ A₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
        ⟨c₁ + c₂, by rw [LinearMap.add_apply, hc₁, hc₂, add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun m ↦ ⟨m, by
        rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
          Int.cast_smul_eq_zsmul]⟩ }
  have hle : fullHeckeAlgebraInt M k ≤ S := by
    rw [fullHeckeAlgebraInt_le_iff]
    exact ⟨fun q hq ↦ ⟨f.eigenvalue ⟨q, hq.pos⟩, f.heckeTCuspNat_eq_eigenvalue_smul hq⟩,
      fun u ↦ ⟨(f.χ u : ℂ), diamondOpCusp_apply_of_mem_cuspFormCharSpace k f.χ u f.mem_charSpace⟩⟩
  exact hle T.2

/-- The canonical Hecke eigenvalue character $\mathbb{T}_{\mathbb{Z}}(M, k) \to \mathbb{C}$ attached
to a full Hecke eigenform $f \in S_k(\Gamma_1(M), \chi)$. -/
noncomputable def eigenformRingHom {M : ℕ} [NeZero M] {k : ℤ} (f : Eigenform M k) :
    fullHeckeAlgebraInt M k →+* ℂ :=
  have eq_of_smul {a b : ℂ} (h : a • f.toCuspForm = b • f.toCuspForm) : a = b :=
    smul_left_injective ℂ f.ne_zero h
  { toFun := fun T ↦ (exists_smul_fullHeckeAlgebraInt f T).choose
    map_one' := eq_of_smul <|
      ((exists_smul_fullHeckeAlgebraInt f 1).choose_spec).symm.trans (one_smul ℂ _).symm
    map_mul' := fun T₁ T₂ ↦ eq_of_smul <| by
      set c₁ := (exists_smul_fullHeckeAlgebraInt f T₁).choose
      set c₂ := (exists_smul_fullHeckeAlgebraInt f T₂).choose
      have h12 := (exists_smul_fullHeckeAlgebraInt f (T₁ * T₂)).choose_spec
      have h1 : T₁.1 f.toCuspForm = c₁ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraInt f T₁).choose_spec
      have h2 : T₂.1 f.toCuspForm = c₂ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraInt f T₂).choose_spec
      exact h12.symm.trans (by
        change T₁.1 (T₂.1 f.toCuspForm) = (c₁ * c₂) • f.toCuspForm
        rw [h2, map_smul, h1, smul_smul, mul_comm c₂ c₁])
    map_zero' := eq_of_smul <|
      ((exists_smul_fullHeckeAlgebraInt f 0).choose_spec).symm.trans (zero_smul ℂ _).symm
    map_add' := fun T₁ T₂ ↦ eq_of_smul <| by
      set c₁ := (exists_smul_fullHeckeAlgebraInt f T₁).choose
      set c₂ := (exists_smul_fullHeckeAlgebraInt f T₂).choose
      have h12 := (exists_smul_fullHeckeAlgebraInt f (T₁ + T₂)).choose_spec
      have h1 : T₁.1 f.toCuspForm = c₁ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraInt f T₁).choose_spec
      have h2 : T₂.1 f.toCuspForm = c₂ • f.toCuspForm :=
        (exists_smul_fullHeckeAlgebraInt f T₂).choose_spec
      exact h12.symm.trans (by
        change T₁.1 f.toCuspForm + T₂.1 f.toCuspForm = (c₁ + c₂) • f.toCuspForm
        rw [h1, h2, add_smul]) }

/-- Defining action of `eigenformRingHom f`: every $T \in \mathbb{T}_{\mathbb{Z}}(M, k)$ acts on
`f.toCuspForm` by `eigenformRingHom f T`. -/
theorem eigenformRingHom_smul {M : ℕ} [NeZero M] {k : ℤ} (f : Eigenform M k)
    (T : fullHeckeAlgebraInt M k) :
    T.1 f.toCuspForm = eigenformRingHom f T • f.toCuspForm :=
  (exists_smul_fullHeckeAlgebraInt f T).choose_spec

@[simp, grind =]
theorem eigenformRingHom_heckeTCuspNat {M : ℕ} [NeZero M] {k : ℤ} (f : Eigenform M k)
    {q : ℕ} (hq : q.Prime) :
    eigenformRingHom f ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
      heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩ = f.eigenvalue ⟨q, hq.pos⟩ :=
  smul_left_injective ℂ f.ne_zero <|
    (eigenformRingHom_smul f _).symm.trans (f.heckeTCuspNat_eq_eigenvalue_smul hq)

@[simp, grind =]
theorem eigenformRingHom_diamondOpCusp {M : ℕ} [NeZero M] {k : ℤ} (f : Eigenform M k)
    (u : (ZMod M)ˣ) :
    eigenformRingHom f ⟨diamondOpCusp k u, diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩ =
      (f.χ u : ℂ) :=
  smul_left_injective ℂ f.ne_zero <|
    (eigenformRingHom_smul f _).symm.trans
      (diamondOpCusp_apply_of_mem_cuspFormCharSpace k f.χ u f.mem_charSpace)

@[simp, grind =]
theorem eigenformRingHom_classicalHeckeTCusp {M k : ℕ} [NeZero M] (hk : 1 ≤ k)
    (f : Eigenform M (k : ℤ)) (n : ℕ+) :
    eigenformRingHom f ⟨classicalHeckeTCusp M k n,
      classicalHeckeTCusp_mem_fullHeckeAlgebraInt M k n⟩ = f.eigenvalue n :=
  smul_left_injective ℂ f.ne_zero <|
    (eigenformRingHom_smul f _).symm.trans (classicalHeckeTCusp_eigenform hk f n)

/-- For weight $k \ge 2$ and any full Hecke eigenform $f \in S_k(\Gamma_1(M), \chi)$, every Hecke
eigenvalue `f.eigenvalue n` ($n \ge 1$) is an algebraic integer. -/
theorem isIntegral_eigenvalue {M k : ℕ} [NeZero M] (hk : 2 ≤ k)
    (f : Eigenform M (k : ℤ)) (n : ℕ+) :
    IsIntegral ℤ (f.eigenvalue n) := by
  have _ : Module.Finite ℤ (fullHeckeAlgebraInt M (k : ℤ)) :=
    moduleFinite_fullHeckeAlgebraInt M (by exact_mod_cast hk)
  let φ : fullHeckeAlgebraInt M (k : ℤ) →ₐ[ℤ] ℂ :=
    (eigenformRingHom f).toIntAlgHom
  rw [← eigenformRingHom_classicalHeckeTCusp (by omega : 1 ≤ k) f n]
  exact (Algebra.IsIntegral.isIntegral
    (⟨classicalHeckeTCusp M k n, classicalHeckeTCusp_mem_fullHeckeAlgebraInt M k n⟩ :
      fullHeckeAlgebraInt M (k : ℤ))).map φ

/-- For weight $k \ge 2$ and any normalized full Hecke eigenform $f \in S_k(\Gamma_1(M), \chi)$
($a_1(f) = 1$), every Fourier coefficient $a_n(f)$ ($n \in \mathbb{N}$) is an algebraic integer. -/
theorem isIntegral_qExpansion_coeff {M k : ℕ} [NeZero M] (hk : 2 ≤ k)
    (f : Eigenform M (k : ℤ)) (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1) (n : ℕ) :
    IsIntegral ℤ ((qExpansion 1 f.toCuspForm).coeff n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (one_mem_strictPeriods_Gamma1_map M)]
    exact isIntegral_zero
  · let np : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn0⟩
    have hcoeff := f.qExpansion_coeff_eq_eigenvalue_mul_coeff_one np
    rw [hnorm, mul_one] at hcoeff
    change IsIntegral ℤ ((qExpansion 1 f.toCuspForm).coeff np)
    rw [hcoeff]
    exact isIntegral_eigenvalue hk f np

end ClassicalCompositeHecke

/-! ### Level restriction along $N p^{r'+1} \mid N p^{r'+2}$ and diamond generator -/

section LevelRestrictionAndGammaUnit

/-- Nonvanishing of the level $N p^{r'+1}$ for prime $p$ and nonzero $N$. -/
instance instNeZeroLevelMulPow (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N] :
    NeZero (N * p ^ (r' + 1)) :=
  ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ hp.out.ne_zero)⟩

/-- Divisibility $1 \cdot (N p^{r'+1}) \mid N p^{r'+2}$. -/
theorem level_one_mul_dvd_succ (p N r' : ℕ) :
    1 * (N * p ^ (r' + 1)) ∣ N * p ^ (r' + 2) :=
  ⟨p, by ring⟩

/-- Divisibility $N p^{r'+1} \mid N p^{r'+2}$. -/
theorem level_dvd_succ (p N r' : ℕ) :
    N * p ^ (r' + 1) ∣ N * p ^ (r' + 2) :=
  ⟨p, by ring⟩

/-- The injective degeneracy map $V_1 : S_2(\Gamma_1(N p^{r'+1})) \hookrightarrow
S_2(\Gamma_1(N p^{r'+2}))$. -/
noncomputable def levelRaiseOneMap (p N r' : ℕ) :
    CuspForm ((Gamma1 (N * p ^ (r' + 1))).map (mapGL ℝ)) 2 →ₗ[ℂ]
      CuspForm ((Gamma1 (N * p ^ (r' + 2))).map (mapGL ℝ)) 2 :=
  CuspForm.levelRaiseₗ 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd (level_one_mul_dvd_succ p N r'))

@[simp]
theorem levelRaiseOneMap_apply (p N r' : ℕ)
    (f : CuspForm ((Gamma1 (N * p ^ (r' + 1))).map (mapGL ℝ)) 2) :
    levelRaiseOneMap p N r' f =
      CuspForm.levelRaise 1
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (level_one_mul_dvd_succ p N r')) f :=
  CuspForm.levelRaiseₗ_apply 1 _ f

/-- Injectivity of `levelRaiseOneMap p N r'`. -/
theorem injective_levelRaiseOneMap (p N r' : ℕ) :
    Function.Injective (levelRaiseOneMap p N r') :=
  CuspForm.levelRaiseₗ_injective _

/-- Every operator in `fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2` stabilizes the image of
`levelRaiseOneMap p N r'` via an operator in `fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2`. -/
theorem exists_intertwining_fullHeckeAlgebraInt (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (T₂ : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2) :
    ∃ T₁ : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2,
      ∀ f, T₂.1 (levelRaiseOneMap p N r' f) = levelRaiseOneMap p N r' (T₁.1 f) := by
  let S : Subalgebra ℤ (Module.End ℂ (CuspForm ((Gamma1 (N * p ^ (r' + 2))).map (mapGL ℝ)) 2)) :=
    { carrier := {A | ∃ B ∈ fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2,
        ∀ f, A (levelRaiseOneMap p N r' f) = levelRaiseOneMap p N r' (B f)}
      mul_mem' := fun {A₁ A₂} ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩ ↦
        ⟨B₁ * B₂, (fullHeckeAlgebraInt _ 2).mul_mem hB₁ hB₂, fun f ↦ by
          rw [mul_apply_eq_comp, h₂, h₁, mul_apply_eq_comp]⟩
      one_mem' := ⟨1, (fullHeckeAlgebraInt _ 2).one_mem, fun _ ↦ rfl⟩
      add_mem' := fun {A₁ A₂} ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩ ↦
        ⟨B₁ + B₂, (fullHeckeAlgebraInt _ 2).add_mem hB₁ hB₂, fun f ↦ by
          rw [LinearMap.add_apply, h₁, h₂, LinearMap.add_apply, map_add]⟩
      zero_mem' := ⟨0, (fullHeckeAlgebraInt _ 2).zero_mem, fun _ ↦ by
        rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]⟩
      algebraMap_mem' := fun m ↦ ⟨algebraMap ℤ _ m, (fullHeckeAlgebraInt _ 2).algebraMap_mem m,
        fun f ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
            map_zsmul]⟩ }
  have hle : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2 ≤ S := by
    rw [fullHeckeAlgebraInt_le_iff]
    refine ⟨fun q hq ↦ ?_, fun u ↦ ?_⟩
    · refine ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hq, fun f ↦ ?_⟩
      rw [levelRaiseOneMap_apply, levelRaiseOneMap_apply]
      by_cases hcop : q.Coprime (N * p ^ (r' + 2))
      · exact heckeTCuspNat_levelRaise 2 (level_one_mul_dvd_succ p N r') hq hcop f
      · have _ : NeZero q := ⟨hq.ne_zero⟩
        have hq_dvd₂ : q ∣ N * p ^ (r' + 2) := by simpa [hq.coprime_iff_not_dvd] using hcop
        have hq_dvd₁ : q ∣ N * p ^ (r' + 1) := by
          have hmul : N * p ^ (r' + 2) = (N * p ^ (r' + 1)) * p := by ring
          rw [hmul] at hq_dvd₂
          rcases hq.dvd_mul.mp hq_dvd₂ with h | h
          · exact h
          · exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self p (Nat.succ_ne_zero r'))) N
        have hpf : q.primeFactors ⊆ (N * p ^ (r' + 1)).primeFactors :=
          Nat.primeFactors_mono hq_dvd₁ (NeZero.ne _)
        exact heckeTCuspNat_levelRaise_of_primeFactors_subset 2 (level_one_mul_dvd_succ p N r')
          hpf (Nat.coprime_one_right q) f
    · refine ⟨diamondOpCusp 2 (ZMod.unitsMap (level_dvd_succ p N r') u),
        diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 _, fun f ↦ ?_⟩
      rw [levelRaiseOneMap_apply, levelRaiseOneMap_apply]
      exact CuspForm.diamondOpCusp_levelRaise (level_one_mul_dvd_succ p N r') 2 u f
  obtain ⟨B, hB, hBf⟩ := hle T₂.2
  exact ⟨⟨B, hB⟩, hBf⟩

/-- Canonical $\mathbb{Z}$-algebra restriction homomorphism
$\mathbb{T}_{\mathbb{Z}}(N p^{r'+2}, 2) \to \mathbb{T}_{\mathbb{Z}}(N p^{r'+1}, 2)$ induced by
the injective degeneracy embedding $V_1 : S_2(\Gamma_1(N p^{r'+1})) \hookrightarrow
S_2(\Gamma_1(N p^{r'+2}))$. -/
noncomputable def levelSuccAlgHom (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2 →ₐ[ℤ] fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2 :=
  have eq_of_intertwine {A B : fullHeckeAlgebraInt (N * p ^ (r' + 1)) 2}
      (h : ∀ f, levelRaiseOneMap p N r' (A.1 f) = levelRaiseOneMap p N r' (B.1 f)) : A = B :=
    Subtype.ext <| LinearMap.ext fun f ↦ injective_levelRaiseOneMap p N r' (h f)
  { toFun := fun T ↦ (exists_intertwining_fullHeckeAlgebraInt p N r' T).choose
    map_one' := eq_of_intertwine fun f ↦
      (exists_intertwining_fullHeckeAlgebraInt p N r' 1).choose_spec f |>.symm
    map_mul' := fun T₁ T₂ ↦ eq_of_intertwine fun f ↦ by
      have h12 := (exists_intertwining_fullHeckeAlgebraInt p N r' (T₁ * T₂)).choose_spec f
      have h1 := (exists_intertwining_fullHeckeAlgebraInt p N r' T₁).choose_spec
      have h2 := (exists_intertwining_fullHeckeAlgebraInt p N r' T₂).choose_spec f
      exact h12.symm.trans (by
        change T₁.1 (T₂.1 (levelRaiseOneMap p N r' f)) = _
        rw [h2, h1]; rfl)
    map_zero' := eq_of_intertwine fun f ↦
      (exists_intertwining_fullHeckeAlgebraInt p N r' 0).choose_spec f |>.symm.trans (by
        rw [Subalgebra.coe_zero, Subalgebra.coe_zero, LinearMap.zero_apply, LinearMap.zero_apply,
          map_zero])
    map_add' := fun T₁ T₂ ↦ eq_of_intertwine fun f ↦ by
      have h12 := (exists_intertwining_fullHeckeAlgebraInt p N r' (T₁ + T₂)).choose_spec f
      have h1 := (exists_intertwining_fullHeckeAlgebraInt p N r' T₁).choose_spec f
      have h2 := (exists_intertwining_fullHeckeAlgebraInt p N r' T₂).choose_spec f
      exact h12.symm.trans (by
        change T₁.1 (levelRaiseOneMap p N r' f) + T₂.1 (levelRaiseOneMap p N r' f) = _
        rw [h1, h2, ← map_add]; rfl)
    commutes' := fun m ↦ eq_of_intertwine fun f ↦ by
      have hm := (exists_intertwining_fullHeckeAlgebraInt p N r' (algebraMap ℤ _ m)).choose_spec f
      exact hm.symm.trans (by
        rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
          map_zsmul]) }

private lemma levelRaiseOneMap_levelSuccAlgHom (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2)
    (f : CuspForm ((Gamma1 (N * p ^ (r' + 1))).map (mapGL ℝ)) 2) :
    levelRaiseOneMap p N r' ((levelSuccAlgHom p N r' T).1 f) =
      T.1 (levelRaiseOneMap p N r' f) :=
  ((exists_intertwining_fullHeckeAlgebraInt p N r' T).choose_spec f).symm

/-- Defining intertwining relation of `levelSuccAlgHom p N r'` along the degeneracy map $V_1$. -/
theorem levelRaise_levelSuccAlgHom (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (T : fullHeckeAlgebraInt (N * p ^ (r' + 2)) 2)
    (f : CuspForm ((Gamma1 (N * p ^ (r' + 1))).map (mapGL ℝ)) 2) :
    CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd (level_one_mul_dvd_succ p N r'))
      ((levelSuccAlgHom p N r' T).1 f) =
      T.1 (CuspForm.levelRaise 1
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (level_one_mul_dvd_succ p N r')) f) := by
  rw [← levelRaiseOneMap_apply, ← levelRaiseOneMap_apply]
  exact levelRaiseOneMap_levelSuccAlgHom p N r' T f

/-- `levelSuccAlgHom` maps every prime Hecke operator $T_q$ at level $N p^{r'+2}$ to $T_q$ at
level $N p^{r'+1}$. -/
@[simp, grind =]
theorem levelSuccAlgHom_heckeTCuspNat (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    {q : ℕ} (hq : q.Prime) :
    levelSuccAlgHom p N r'
      ⟨@heckeTCuspNat (N * p ^ (r' + 2)) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hq⟩ =
      ⟨@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 q ⟨hq.ne_zero⟩,
        heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hq⟩ := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ injective_levelRaiseOneMap p N r' ?_
  rw [levelRaiseOneMap_levelSuccAlgHom, levelRaiseOneMap_apply, levelRaiseOneMap_apply]
  change @heckeTCuspNat (N * p ^ (r' + 2)) _ 2 q ⟨hq.ne_zero⟩ _ =
    CuspForm.levelRaise 1 _ (@heckeTCuspNat (N * p ^ (r' + 1)) _ 2 q ⟨hq.ne_zero⟩ f)
  by_cases hcop : q.Coprime (N * p ^ (r' + 2))
  · exact heckeTCuspNat_levelRaise 2 (level_one_mul_dvd_succ p N r') hq hcop f
  · have _ : NeZero q := ⟨hq.ne_zero⟩
    have hq_dvd₂ : q ∣ N * p ^ (r' + 2) := by simpa [hq.coprime_iff_not_dvd] using hcop
    have hq_dvd₁ : q ∣ N * p ^ (r' + 1) := by
      have hmul : N * p ^ (r' + 2) = (N * p ^ (r' + 1)) * p := by ring
      rw [hmul] at hq_dvd₂
      rcases hq.dvd_mul.mp hq_dvd₂ with h | h
      · exact h
      · exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self p (Nat.succ_ne_zero r'))) N
    exact heckeTCuspNat_levelRaise_of_primeFactors_subset 2 (level_one_mul_dvd_succ p N r')
      (Nat.primeFactors_mono hq_dvd₁ (NeZero.ne _)) (Nat.coprime_one_right q) f

/-- `levelSuccAlgHom` maps every diamond operator $\langle u \rangle$ at level $N p^{r'+2}$ to the
reduced diamond operator $\langle \bar{u} \rangle$ at level $N p^{r'+1}$. -/
@[simp, grind =]
theorem levelSuccAlgHom_diamondOpCusp (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (u : (ZMod (N * p ^ (r' + 2)))ˣ) :
    levelSuccAlgHom p N r' ⟨diamondOpCusp 2 u, diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 u⟩ =
      ⟨diamondOpCusp 2 (ZMod.unitsMap (level_dvd_succ p N r') u),
        diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 _⟩ := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ injective_levelRaiseOneMap p N r' ?_
  rw [levelRaiseOneMap_levelSuccAlgHom, levelRaiseOneMap_apply, levelRaiseOneMap_apply]
  exact CuspForm.diamondOpCusp_levelRaise (level_one_mul_dvd_succ p N r') 2 u f

private lemma coprime_level_succ_iff (p N r' q : ℕ) :
    q.Coprime (N * p ^ (r' + 2)) ↔ q.Coprime (N * p ^ (r' + 1)) := by
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]

private lemma classicalHeckePrimePow_intertwine (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    {q : ℕ} (hq : q.Prime) (v : ℕ)
    (f : CuspForm ((Gamma1 (N * p ^ (r' + 1))).map (mapGL ℝ)) 2) :
    classicalHeckePrimePow (N * p ^ (r' + 2)) 2 q v (levelRaiseOneMap p N r' f) =
      levelRaiseOneMap p N r' (classicalHeckePrimePow (N * p ^ (r' + 1)) 2 q v f) := by
  induction v using Nat.twoStepInduction with
  | zero => rfl
  | one =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero]
      have h := congrArg Subtype.val (levelSuccAlgHom_heckeTCuspNat p N r' hq)
      have h2 := levelRaiseOneMap_levelSuccAlgHom p N r'
        ⟨@heckeTCuspNat (N * p ^ (r' + 2)) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hq⟩ f
      rw [h] at h2
      exact h2.symm
  | more r ih₀ ih₁ =>
      simp only [classicalHeckePrimePow, dite_eq_right hq.ne_zero, LinearMap.sub_apply,
        mul_apply_eq_comp, map_sub]
      congr 1
      · rw [ih₁]
        have h := congrArg Subtype.val (levelSuccAlgHom_heckeTCuspNat p N r' hq)
        have h2 := levelRaiseOneMap_levelSuccAlgHom p N r'
          ⟨@heckeTCuspNat (N * p ^ (r' + 2)) _ 2 q ⟨hq.ne_zero⟩,
            heckeTCuspNat_mem_fullHeckeAlgebraInt _ 2 hq⟩
          (classicalHeckePrimePow (N * p ^ (r' + 1)) 2 q (r + 1) f)
        rw [h] at h2
        exact h2.symm
      · by_cases hcop₂ : q.Coprime (N * p ^ (r' + 2))
        · have hcop₁ : q.Coprime (N * p ^ (r' + 1)) :=
            (coprime_level_succ_iff p N r' q).mp hcop₂
          rw [dite_eq_left hcop₂, dite_eq_left hcop₁, LinearMap.smul_apply, LinearMap.smul_apply,
            map_zsmul, ih₀]
          congr 1
          have h := congrArg Subtype.val
            (levelSuccAlgHom_diamondOpCusp p N r' (ZMod.unitOfCoprime q hcop₂))
          have h2 := levelRaiseOneMap_levelSuccAlgHom p N r'
            ⟨diamondOpCusp 2 (ZMod.unitOfCoprime q hcop₂),
              diamondOpCusp_mem_fullHeckeAlgebraInt _ 2 _⟩
            (classicalHeckePrimePow (N * p ^ (r' + 1)) 2 q r f)
          rw [h] at h2
          have hunits : ZMod.unitsMap (level_dvd_succ p N r') (ZMod.unitOfCoprime q hcop₂) =
              ZMod.unitOfCoprime q hcop₁ := by
            ext
            simp [ZMod.unitsMap_def, ZMod.coe_unitOfCoprime]
          rw [hunits] at h2
          exact h2.symm
        · have hcop₁ : ¬ q.Coprime (N * p ^ (r' + 1)) :=
            mt (coprime_level_succ_iff p N r' q).mpr hcop₂
          rw [dite_eq_right hcop₂, dite_eq_right hcop₁, LinearMap.zero_apply, LinearMap.zero_apply,
            map_zero]

/-- `levelSuccAlgHom` maps every classical composite Hecke operator $T_n$ at level $N p^{r'+2}$ to
$T_n$ at level $N p^{r'+1}$. -/
@[simp, grind =]
theorem levelSuccAlgHom_classicalHeckeTCusp (p N r' n : ℕ) [Fact p.Prime] [NeZero N] :
    levelSuccAlgHom p N r'
      ⟨classicalHeckeTCusp (N * p ^ (r' + 2)) 2 n,
        classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 n⟩ =
      ⟨classicalHeckeTCusp (N * p ^ (r' + 1)) 2 n,
        classicalHeckeTCusp_mem_fullHeckeAlgebraInt _ 2 n⟩ := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ injective_levelRaiseOneMap p N r' ?_
  rw [levelRaiseOneMap_levelSuccAlgHom]
  change classicalHeckeTCusp (N * p ^ (r' + 2)) 2 n (levelRaiseOneMap p N r' f) =
    levelRaiseOneMap p N r' (classicalHeckeTCusp (N * p ^ (r' + 1)) 2 n f)
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [classicalHeckeTCusp_def, classicalHeckeTCusp_def,
        TauCeti.Nat.primePowerProd_zero, TauCeti.Nat.primePowerProd_zero]
      rfl
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn0) with h1 | hlt
    · rw [← h1, classicalHeckeTCusp_one, classicalHeckeTCusp_one]
      rfl
    obtain ⟨hq, hdiv_lt, hmul₂⟩ := classicalHeckeTCusp_of_one_lt (N * p ^ (r' + 2)) 2 hlt
    obtain ⟨-, -, hmul₁⟩ := classicalHeckeTCusp_of_one_lt (N * p ^ (r' + 1)) 2 hlt
    rw [hmul₂, hmul₁, mul_apply_eq_comp, mul_apply_eq_comp, ih _ hdiv_lt f,
      classicalHeckePrimePow_intertwine p N r' hq]

/-- Prime-to-$p$ factorization of the level $N p^{r'+1}$. -/
theorem level_eq_ordCompl_mul_pow (p N r' : ℕ) :
    N * p ^ (r' + 1) = ordCompl[p] N * p ^ (N.factorization p + r' + 1) := by
  calc
    N * p ^ (r' + 1) = (p ^ N.factorization p * ordCompl[p] N) * p ^ (r' + 1) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self N p]
    _ = ordCompl[p] N * (p ^ N.factorization p * p ^ (r' + 1)) := by ring
    _ = ordCompl[p] N * p ^ (N.factorization p + r' + 1) := by rw [← pow_add, add_assoc]

/-- Coprimality of $\mathrm{ordCompl}_p(N)$ and $p^{v_p(N) + r' + 1}$. -/
theorem coprime_ordCompl_pow (p N r' : ℕ) [hp : Fact p.Prime] [NeZero N] :
    (ordCompl[p] N).Coprime (p ^ (N.factorization p + r' + 1)) :=
  (Nat.coprime_ordCompl hp.out (NeZero.ne N)).symm.pow_right _

/-- Coprimality of $1 + p$ and $p^e$. -/
theorem coprime_one_add_p_pow (p e : ℕ) : (1 + p).Coprime (p ^ e) := by
  have h1 : (p + 1).Coprime p := by simp
  rw [add_comm]
  exact h1.pow_right e

/-- The Chinese-remainder ring equivalence
$\mathbb{Z}/(N p^{r'+1})\mathbb{Z} \simeq
\mathbb{Z}/N_0\mathbb{Z} \times \mathbb{Z}/p^{v_p(N)+r'+1}\mathbb{Z}$,
where $N_0 = \mathrm{ordCompl}_p(N)$. -/
noncomputable def levelCRTEquiv (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    ZMod (N * p ^ (r' + 1)) ≃+* ZMod (ordCompl[p] N) × ZMod (p ^ (N.factorization p + r' + 1)) :=
  (ZMod.ringEquivCongr (level_eq_ordCompl_mul_pow p N r')).trans
    (ZMod.chineseRemainder (coprime_ordCompl_pow p N r'))

@[simp, grind =]
theorem fst_levelCRTEquiv (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (x : ZMod (N * p ^ (r' + 1))) :
    (levelCRTEquiv p N r' x).1 =
      ZMod.castHom (show ordCompl[p] N ∣ N * p ^ (r' + 1) from
        (Nat.ordCompl_dvd N p).trans (dvd_mul_right _ _)) (ZMod (ordCompl[p] N)) x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simp [levelCRTEquiv]

@[simp, grind =]
theorem snd_levelCRTEquiv (p N r' : ℕ) [Fact p.Prime] [NeZero N]
    (x : ZMod (N * p ^ (r' + 1))) :
    (levelCRTEquiv p N r' x).2 =
      ZMod.castHom (show p ^ (N.factorization p + r' + 1) ∣ N * p ^ (r' + 1) by
        rw [level_eq_ordCompl_mul_pow p N r']; exact dvd_mul_left _ _)
        (ZMod (p ^ (N.factorization p + r' + 1))) x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simp [levelCRTEquiv]

/-- The canonical $1 + p\mathbb{Z}_p$ diamond generator $\gamma_{r'} \in
(\mathbb{Z}/(N p^{r'+1})\mathbb{Z})^\times$ congruent to $1$ modulo $\mathrm{ordCompl}_p(N)$ and to
$1 + p$ modulo $p^{v_p(N)+r'+1}$. -/
noncomputable def gammaUnit (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    (ZMod (N * p ^ (r' + 1)))ˣ :=
  Units.mapEquiv (levelCRTEquiv p N r').symm.toMulEquiv
    (MulEquiv.prodUnits.symm
      (1, ZMod.unitOfCoprime (1 + p) (coprime_one_add_p_pow p (N.factorization p + r' + 1))))

private lemma levelCRTEquiv_gammaUnit (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    levelCRTEquiv p N r' (gammaUnit p N r' : ZMod (N * p ^ (r' + 1))) =
      (1, 1 + (p : ZMod (p ^ (N.factorization p + r' + 1)))) := by
  change levelCRTEquiv p N r' ((levelCRTEquiv p N r').symm _) = _
  rw [RingEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  change Units.val (ZMod.unitOfCoprime (1 + p)
    (coprime_one_add_p_pow p (N.factorization p + r' + 1))) = _
  simp [ZMod.coe_unitOfCoprime]

private lemma zmod_ringHom_eq {M : ℕ} {S : Type*} [NonAssocRing S] (f g : ZMod M →+* S) :
    f = g := by
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simp

/-- When $p \nmid N$, `gammaUnit p N r'` reduces modulo $N$ to $1$ and modulo $p^{r'+1}$ to
$1 + p$. -/
theorem gammaUnit_spec_of_not_dvd (p N r' : ℕ) [Fact p.Prime] [NeZero N] (hpN : ¬ p ∣ N) :
    ZMod.castHom (dvd_mul_right N (p ^ (r' + 1))) (ZMod N)
        (gammaUnit p N r' : ZMod (N * p ^ (r' + 1))) = 1 ∧
      ZMod.castHom (dvd_mul_left (p ^ (r' + 1)) N) (ZMod (p ^ (r' + 1)))
        (gammaUnit p N r' : ZMod (N * p ^ (r' + 1))) = 1 + (p : ZMod (p ^ (r' + 1))) := by
  have hv : N.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpN
  have hord : ordCompl[p] N = N := by rw [hv, pow_zero, Nat.div_one]
  have hpair := levelCRTEquiv_gammaUnit p N r'
  have h1 : ZMod.castHom _ (ZMod (ordCompl[p] N)) (gammaUnit p N r' : ZMod (N * p ^ (r' + 1))) =
      1 := (fst_levelCRTEquiv p N r' _).symm.trans (congrArg Prod.fst hpair)
  have h2 : ZMod.castHom _ (ZMod (p ^ (N.factorization p + r' + 1)))
      (gammaUnit p N r' : ZMod (N * p ^ (r' + 1))) =
      1 + (p : ZMod (p ^ (N.factorization p + r' + 1))) :=
    (snd_levelCRTEquiv p N r' _).symm.trans (congrArg Prod.snd hpair)
  refine ⟨?_, ?_⟩
  · have hhom : (ZMod.ringEquivCongr hord).toRingHom.comp
        (ZMod.castHom (show ordCompl[p] N ∣ N * p ^ (r' + 1) from
          (Nat.ordCompl_dvd N p).trans (dvd_mul_right _ _)) (ZMod (ordCompl[p] N))) =
        ZMod.castHom (dvd_mul_right N (p ^ (r' + 1))) (ZMod N) :=
      zmod_ringHom_eq _ _
    have hcast := congrArg (ZMod.ringEquivCongr hord).toRingHom h1
    rw [← RingHom.comp_apply, hhom, map_one] at hcast
    exact hcast
  · have heq : p ^ (N.factorization p + r' + 1) = p ^ (r' + 1) :=
      congrArg (p ^ ·) (by omega)
    have hhom : (ZMod.ringEquivCongr heq).toRingHom.comp
        (ZMod.castHom (show p ^ (N.factorization p + r' + 1) ∣ N * p ^ (r' + 1) by
          rw [level_eq_ordCompl_mul_pow p N r']; exact dvd_mul_left _ _)
          (ZMod (p ^ (N.factorization p + r' + 1)))) =
        ZMod.castHom (dvd_mul_left (p ^ (r' + 1)) N) (ZMod (p ^ (r' + 1))) :=
      zmod_ringHom_eq _ _
    have hcast := congrArg (ZMod.ringEquivCongr heq).toRingHom h2
    rw [← RingHom.comp_apply, hhom, map_add, map_one, map_natCast] at hcast
    exact hcast

/-- Compatibility of `gammaUnit` with reduction along $N p^{r'+1} \mid N p^{r'+2}$. -/
@[simp, grind =]
theorem unitsMap_gammaUnit (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    ZMod.unitsMap (level_dvd_succ p N r') (gammaUnit p N (r' + 1)) = gammaUnit p N r' := by
  refine Units.ext <| (levelCRTEquiv p N r').injective <| Prod.ext ?_ ?_
  · rw [fst_levelCRTEquiv, ZMod.unitsMap_val,
      ← ZMod.castHom_apply (h := level_dvd_succ p N r'), ← RingHom.comp_apply]
    have hhom : (ZMod.castHom (show ordCompl[p] N ∣ N * p ^ (r' + 1) from
          (Nat.ordCompl_dvd N p).trans (dvd_mul_right _ _)) (ZMod (ordCompl[p] N))).comp
        (ZMod.castHom (level_dvd_succ p N r') (ZMod (N * p ^ (r' + 1)))) =
        ZMod.castHom (show ordCompl[p] N ∣ N * p ^ ((r' + 1) + 1) from
          (Nat.ordCompl_dvd N p).trans (dvd_mul_right _ _)) (ZMod (ordCompl[p] N)) :=
      zmod_ringHom_eq _ _
    rw [hhom, ← fst_levelCRTEquiv p N (r' + 1), levelCRTEquiv_gammaUnit, levelCRTEquiv_gammaUnit]
  · rw [snd_levelCRTEquiv, ZMod.unitsMap_val,
      ← ZMod.castHom_apply (h := level_dvd_succ p N r'), ← RingHom.comp_apply]
    have hdvd_pow : p ^ (N.factorization p + r' + 1) ∣ p ^ (N.factorization p + (r' + 1) + 1) :=
      pow_dvd_pow p (by omega)
    have hhom : (ZMod.castHom (show p ^ (N.factorization p + r' + 1) ∣ N * p ^ (r' + 1) by
          rw [level_eq_ordCompl_mul_pow p N r']; exact dvd_mul_left _ _)
          (ZMod (p ^ (N.factorization p + r' + 1)))).comp
        (ZMod.castHom (level_dvd_succ p N r') (ZMod (N * p ^ (r' + 1)))) =
        (ZMod.castHom hdvd_pow (ZMod (p ^ (N.factorization p + r' + 1)))).comp
          (ZMod.castHom (show p ^ (N.factorization p + (r' + 1) + 1) ∣ N * p ^ ((r' + 1) + 1) by
            rw [level_eq_ordCompl_mul_pow p N (r' + 1)]; exact dvd_mul_left _ _)
            (ZMod (p ^ (N.factorization p + (r' + 1) + 1)))) :=
      zmod_ringHom_eq _ _
    rw [hhom, RingHom.comp_apply, ← snd_levelCRTEquiv p N (r' + 1), levelCRTEquiv_gammaUnit,
      levelCRTEquiv_gammaUnit]
    dsimp only
    rw [map_add, map_one, map_natCast]

private lemma pow_succ_dvd_one_add_p_pow_sub_one (p a : ℕ) :
    (p : ℤ) ^ (a + 1) ∣ (1 + (p : ℤ)) ^ (p ^ a) - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
      obtain ⟨c, hc⟩ := ih
      set z : ℤ := (1 + (p : ℤ)) ^ (p ^ a) - 1
      have hz : (1 + (p : ℤ)) ^ (p ^ a) = 1 + z := by omega
      rw [pow_succ p a, pow_mul, hz, add_comm (1 : ℤ) z, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_right]
      refine Finset.dvd_sum fun k _ ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [zero_add, pow_one, Nat.choose_one_right, hc]
        exact ⟨c, by ring⟩
      · have hsq : z ^ 2 ∣ z ^ (k + 1) := pow_dvd_pow z (by omega)
        have hp2 : (p : ℤ) ^ (a + 2) ∣ z ^ 2 := by
          rw [hc, mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : a + 2 ≤ (a + 1) * 2)) (c ^ 2)
        exact (hp2.trans hsq).mul_right _

/-- The $p^{v_p(N)+r'}$-th power of `gammaUnit p N r'` equals $1$ in
$(\mathbb{Z}/(N p^{r'+1})\mathbb{Z})^\times$. -/
theorem gammaUnit_pow_eq_one (p N r' : ℕ) [Fact p.Prime] [NeZero N] :
    (gammaUnit p N r') ^ (p ^ (N.factorization p + r')) = 1 := by
  refine Units.ext <| (levelCRTEquiv p N r').injective ?_
  rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, levelCRTEquiv_gammaUnit,
    Prod.pow_mk, one_pow]
  refine Prod.ext rfl ?_
  have hdvd := pow_succ_dvd_one_add_p_pow_sub_one p (N.factorization p + r')
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
  push_cast at hdvd
  exact sub_eq_zero.mp (by simpa [add_assoc] using hdvd)

end LevelRestrictionAndGammaUnit

end HidaFamily
