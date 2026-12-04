module

public import PaperLib.FieldTheory.Separable.MacLane
public import PaperLib.RingTheory.Jacobson.PerfectClosure
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.PerfectClosure
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Iterated Frobenius Pullbacks and Inverse-Frobenius Constant Extensions

Let `F / K` be an algebraic function field of one variable over a field `K` of prime characteristic
`p`. For every `n : ℕ`, this module develops the `n`-th *Frobenius pullback*
`F_n = K · F^{p^n}` (`FunctionField.frobeniusPullback K F p n`), the inverse-Frobenius constant
field extension `K^{p^{-n}} ⊆ PerfectClosure K p` (`FunctionField.invFrobField K p n`), the
constant field extension `F^{(n)} = F · K^{p^{-n}}` (`FunctionField.frobConstantExt K F p n`), and
the canonical semilinear Frobenius isomorphism `F^{(n)} / K^{p^{-n}} ≃ F_n / K`.

## Main declarations

* `FunctionField.frobeniusPullback`: the `n`-th Frobenius pullback `F_n = K(F^{p^n})` as an
  intermediate field of `F / K`, with `frobeniusPullback_def`, `frobeniusPullback_zero`,
  `pow_mem_frobeniusPullback`, `frobeniusPullback_antitone`,
  `isPurelyInseparable_frobeniusPullback`, `isFunctionField_frobeniusPullback`,
  `isIntegrallyClosedIn_frobeniusPullback`, `isGeometricallyReduced_frobeniusPullback`,
  `map_val_frobeniusPullback`, `finrank_frobeniusPullback_one`, `finrank_frobeniusPullback`, and
  `relfinrank_frobeniusPullback_succ`.
* `FunctionField.invFrobField`, `FunctionField.invFrobFieldEquiv`: the inverse-Frobenius subfield
  `K^{p^{-n}} ⊆ PerfectClosure K p`, its `n`-th Frobenius isomorphism `K^{p^{-n}} ≃+* K`,
  monotonicity, `invFrobField_zero`, and `isPurelyInseparable_invFrobField`.
* `FunctionField.perfectClosureMap`, `FunctionField.frobConstantExt`,
  `FunctionField.frobConstantExtEquiv`: the induced embedding
  `PerfectClosure K p →+* PerfectClosure F p`, the constant extension `F^{(n)} = F · K^{p^{-n}}`,
  the semilinear Frobenius isomorphism `F^{(n)} ≃+* F_n` intertwining `K^{p^{-n}} ≃+* K`,
  `isFunctionField_frobConstantExt`, and `genus_frobConstantExt`.
* `TauCeti.Place.restrictFrob`, `TauCeti.Place.extendFrob`: the restricted place `P_n` of `F_n / K`
  and the unique extended place `P^{(n)}` of `F^{(n)} / K^{p^{-n}}`, together with
  `Place.map_extendFrob_eq_restrictFrob`, `Place.degree_extendFrob_eq_degree_restrictFrob`,
  `Place.relativeDegree_restrictFrob_succ_mem`, `Place.finSepDegree_residueField_restrictFrob`,
  `Place.ramificationIdx_extendFrob_mul_restrictFrob`, and
  `Place.ramificationIdx_extendFrob_succ_mul_restrictFrob_succ`.
* `FunctionField.frobeniusPullback_ratFunc_zmod_two_finrank`,
  `FunctionField.frobeniusPullback_ratFunc_zmod_two_lt_top`: concrete `[Nontrivial]` witnesses over
  `K = RatFunc (ZMod 2)` and `F = RatFunc K`.
-/

@[expose] public section

noncomputable section

open Module KaehlerDifferential TauCeti
open scoped IntermediateField

namespace FunctionField

/-! ### Iterated Frobenius pullbacks `F_n = K · F^{p^n}` -/

section FrobeniusPullback

variable (K F : Type*) [Field K] [Field F] [Algebra K F] (p : ℕ) [ExpChar F p]

/-- The `n`-th Frobenius pullback `F_n = K · F^{p^n}` of a field extension `F / K` in exponential
characteristic `p`: the intermediate field generated over `K` by the image of the `n`-fold
Frobenius endomorphism `z ↦ z ^ (p ^ n)`. -/
def frobeniusPullback (n : ℕ) : IntermediateField K F :=
  IntermediateField.adjoin K (Set.range (iterateFrobenius F p n))

/-- Definitional formula for `TauCeti.frobeniusPullback`. -/
theorem frobeniusPullback_def (n : ℕ) :
    frobeniusPullback K F p n = IntermediateField.adjoin K (Set.range (iterateFrobenius F p n)) :=
  rfl

/-- The `0`-th Frobenius pullback is the whole field `F`. -/
@[simp]
theorem frobeniusPullback_zero : frobeniusPullback K F p 0 = ⊤ := by
  rw [frobeniusPullback_def, iterateFrobenius_zero]
  simp

/-- Every `p ^ n`-th power in `F` lies in the `n`-th Frobenius pullback `F_n`. -/
@[simp]
theorem pow_mem_frobeniusPullback (n : ℕ) (z : F) : z ^ p ^ n ∈ frobeniusPullback K F p n :=
  IntermediateField.subset_adjoin K _ ⟨z, rfl⟩

/-- The Frobenius pullbacks form an antitone chain `F = F_0 ≥ F_1 ≥ F_2 ≥ ⋯`. -/
theorem frobeniusPullback_antitone : Antitone (frobeniusPullback K F p) := by
  intro m n hmn
  rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  change z ^ p ^ n ∈ frobeniusPullback K F p m
  have hpow : z ^ p ^ n = (z ^ p ^ (n - m)) ^ p ^ m := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hmn]
  rw [hpow]
  exact pow_mem_frobeniusPullback K F p m (z ^ p ^ (n - m))

/-- The ambient field `F` is purely inseparable over its `n`-th Frobenius pullback `F_n`. -/
instance isPurelyInseparable_frobeniusPullback (n : ℕ) :
    IsPurelyInseparable (frobeniusPullback K F p n) F := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro z
  exact ⟨n, ⟨z ^ p ^ n, pow_mem_frobeniusPullback K F p n z⟩, rfl⟩

/-- `F` is algebraic over its `n`-th Frobenius pullback `F_n`. -/
instance isAlgebraic_frobeniusPullback (n : ℕ) :
    Algebra.IsAlgebraic (frobeniusPullback K F p n) F :=
  IsPurelyInseparable.isAlgebraic _ _

/-- `F_{n+1}` embeds into `F_n` as a `K`-algebra. -/
instance instAlgebraFrobeniusPullbackSucc (n : ℕ) :
    Algebra (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) :=
  (IntermediateField.inclusion (frobeniusPullback_antitone K F p (Nat.le_succ n))).toAlgebra

/-- `K → F_{n+1} → F_n` forms a scalar tower. -/
instance isScalarTower_base_frobeniusPullback_succ (n : ℕ) :
    IsScalarTower K (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- `F_{n+1} → F_n → F` forms a scalar tower. -/
instance isScalarTower_frobeniusPullback_succ_top (n : ℕ) :
    IsScalarTower (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) F :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- `F_n` is purely inseparable over `F_{n+1}`. -/
instance isPurelyInseparable_frobeniusPullback_succ (n : ℕ) :
    IsPurelyInseparable (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) :=
  IsPurelyInseparable.tower_bot (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) F

/-- `F_n` is algebraic over `F_{n+1}`. -/
instance isAlgebraic_frobeniusPullback_succ (n : ℕ) :
    Algebra.IsAlgebraic (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) :=
  IsPurelyInseparable.isAlgebraic _ _

variable {K F}

/-- If `F / K` is an algebraic function field of one variable, then so is every Frobenius
pullback `F_n / K`. -/
theorem isFunctionField_frobeniusPullback (hF : IsFunctionField K F) (n : ℕ) :
    IsFunctionField K (frobeniusPullback K F p n) :=
  hF.of_isAlgebraic_top

/-- If `K` is the exact constant field of `F`, then `K` is also the exact constant field of every
Frobenius pullback `F_n`. -/
theorem isIntegrallyClosedIn_frobeniusPullback (hex : IsIntegrallyClosedIn K F) (n : ℕ) :
    IsIntegrallyClosedIn K (frobeniusPullback K F p n) := by
  rw [← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn] at hex ⊢
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hxF : (x : F) ∈ algebraicClosure K F :=
    mem_algebraicClosure_iff.mpr <|
      (mem_algebraicClosure_iff.mp hx).algHom
        (IsScalarTower.toAlgHom K (frobeniusPullback K F p n) F)
  rw [hex, IntermediateField.mem_bot] at hxF
  obtain ⟨c, hc⟩ := hxF
  exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩

/-- If `F / K` is geometrically reduced, then so is every Frobenius pullback `F_n / K`. -/
instance isGeometricallyReduced_frobeniusPullback [Algebra.IsGeometricallyReduced K F] (n : ℕ) :
    Algebra.IsGeometricallyReduced K (frobeniusPullback K F p n) := by
  have : Algebra.IsTranscendentalSeparable K F :=
    (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced K F).mpr inferInstance
  have : Algebra.IsTranscendentalSeparable K (frobeniusPullback K F p n) :=
    Algebra.IsTranscendentalSeparable.tower_bot K (frobeniusPullback K F p n) F
  exact (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced K _).mp this

/-- Taking the `n`-th Frobenius pullback of the `m`-th Frobenius pullback `F_m` produces, as an
intermediate field of `F / K`, the `(m + n)`-th Frobenius pullback `F_{m + n}`. -/
theorem map_val_frobeniusPullback (m n : ℕ) :
    (frobeniusPullback K (frobeniusPullback K F p m) p n).map
        (frobeniusPullback K F p m).val =
      frobeniusPullback K F p (m + n) := by
  conv_lhs =>
    rw [frobeniusPullback_def (K := K) (F := frobeniusPullback K F p m) (p := p) (n := n)]
  rw [IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    change (y : F) ^ p ^ n ∈ frobeniusPullback K F p (m + n)
    have hle : frobeniusPullback K F p m ≤
        ((frobeniusPullback K F p (m + n)).toSubfield.comap
          (iterateFrobenius F p n)).toIntermediateField (fun c ↦ by
            rw [Subfield.mem_comap, iterateFrobenius_def, ← map_pow]
            exact (frobeniusPullback K F p (m + n)).algebraMap_mem _) := by
      rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      change iterateFrobenius F p n (iterateFrobenius F p m z) ∈ frobeniusPullback K F p (m + n)
      rw [← iterateFrobenius_add_apply, add_comm n m]
      exact pow_mem_frobeniusPullback K F p (m + n) z
    exact hle y.2
  · rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    refine IntermediateField.subset_adjoin K _ ?_
    refine ⟨iterateFrobenius (frobeniusPullback K F p m) p n
        ⟨z ^ p ^ m, pow_mem_frobeniusPullback K F p m z⟩, ⟨_, rfl⟩, ?_⟩
    change (z ^ p ^ m) ^ p ^ n = z ^ p ^ (m + n)
    rw [← pow_mul, ← pow_add]

section Degree

variable [Fact p.Prime] [CharP F p]

/-- For a geometrically reduced algebraic function field `F / K` of prime characteristic `p`,
the first Frobenius pullback `F_1 = K · F^p` has index `[F : F_1] = p` in `F`. -/
theorem finrank_frobeniusPullback_one [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) :
    Module.finrank (frobeniusPullback K F p 1) F = p := by
  obtain ⟨x, hxtr, hsep⟩ :=
    hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let _ : Algebra.IsSeparable K⟮x⟯ F := hsep
  set F1 := frobeniusPullback K F p 1
  -- First show `x ∉ F1` using the universal derivation `D K F`.
  let Z : Subfield F :=
    { carrier := {z : F | D K F z = 0}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all
      neg_mem' := fun ha ↦ by simp_all
      mul_mem' := fun ha hb ↦ by simp_all [Derivation.leibniz]
      inv_mem' := fun a ha ↦ by simp_all [Derivation.leibniz_inv] }
  let kerD : IntermediateField K F := Z.toIntermediateField fun c ↦ by simp [Z]
  have hF1_le_kerD : F1 ≤ kerD := by
    change frobeniusPullback K F p 1 ≤ kerD
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    change D K F (z ^ p ^ 1) = 0
    rw [pow_one, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero, zero_smul]
  have hx_not_mem : x ∉ F1 := fun hxF1 ↦
    D_ne_zero_of_separating hxtr (hF1_le_kerD hxF1)
  -- Next show `F1(x) = F`: `F / F1(x)` is both separable (over `K(x) ⊆ F1(x)`) and purely
  -- inseparable (over `F1 ⊆ F1(x)`).
  have hK_le : K⟮x⟯ ≤ (F1⟮x⟯).restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self F1 x)
  let _ : Algebra K⟮x⟯ F1⟮x⟯ := (IntermediateField.inclusion hK_le).toAlgebra
  have : IsScalarTower K⟮x⟯ F1⟮x⟯ F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable F1⟮x⟯ F :=
    Algebra.isSeparable_tower_top_of_isSeparable K⟮x⟯ F1⟮x⟯ F
  have : IsPurelyInseparable F1⟮x⟯ F :=
    IsPurelyInseparable.tower_top F1 F1⟮x⟯ F
  have htop : F1⟮x⟯ = ⊤ := by
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable F1⟮x⟯ F
    exact ((AlgEquiv.ofBijective (Algebra.ofId F1⟮x⟯ F) hbij).toLinearEquiv.finrank_eq).symm.trans
      (Module.finrank_self F1⟮x⟯)
  -- Now `[F : F1] = [F1(x) : F1] = natDegree (minpoly F1 x)`.
  -- Since `x^p ∈ F1` and `x ∉ F1`, `X^p - x^p` is irreducible over `F1` of degree `p`.
  have hxp : x ^ p ∈ F1 := by simpa only [pow_one] using pow_mem_frobeniusPullback K F p 1 x
  let a : F1 := ⟨x ^ p, hxp⟩
  have ha_not_pow : ∀ c : F1, c ^ p ≠ a := fun c hc ↦ by
    have hpow : (c : F) ^ p = x ^ p := congrArg Subtype.val hc
    have hsub : ((c : F) - x) ^ p = 0 := by rw [sub_pow_char, hpow, sub_self]
    have hcx : (c : F) = x := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    exact hx_not_mem (hcx ▸ c.2)
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
    irreducible_X_pow_sub_C_of_prime Fact.out ha_not_pow
  have hmonic : (Polynomial.X ^ p - Polynomial.C a).Monic :=
    Polynomial.monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
  have haeval : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C a) = 0 := by
    simp [a]
  have hmin : minpoly F1 x = Polynomial.X ^ p - Polynomial.C a :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  have hxint : IsIntegral F1 x := ⟨Polynomial.X ^ p - Polynomial.C a, hmonic, haeval⟩
  rw [← IntermediateField.finrank_top' (F := F1) (E := F), ← htop,
    IntermediateField.adjoin.finrank hxint, hmin,
    Polynomial.natDegree_X_pow_sub_C]

/-- For a geometrically reduced algebraic function field `F / K` of prime characteristic `p`,
the `n`-th Frobenius pullback `F_n = K · F^{p^n}` satisfies `[F : F_n] = p ^ n`. -/
theorem finrank_frobeniusPullback [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (n : ℕ) :
    Module.finrank (frobeniusPullback K F p n) F = p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, frobeniusPullback_zero]
    exact IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl
  | succ n ih =>
    have hFn : IsFunctionField K (frobeniusPullback K F p n) :=
      isFunctionField_frobeniusPullback p hF n
    have hstep : Module.finrank (frobeniusPullback K (frobeniusPullback K F p n) p 1)
        (frobeniusPullback K F p n) = p :=
      finrank_frobeniusPullback_one p hFn
    have hle : frobeniusPullback K F p (n + 1) ≤ frobeniusPullback K F p n :=
      frobeniusPullback_antitone K F p (Nat.le_succ n)
    have hrel : IntermediateField.relfinrank (frobeniusPullback K F p (n + 1))
        (frobeniusPullback K F p n) = p := by
      rw [← map_val_frobeniusPullback p n 1]
      have htop : (frobeniusPullback K F p n) =
          (⊤ : IntermediateField K (frobeniusPullback K F p n)).map
            (frobeniusPullback K F p n).val := by
        rw [← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      conv_lhs => rhs; rw [htop]
      rw [IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right]
      exact hstep
    rw [← IntermediateField.relfinrank_mul_finrank_top hle, hrel, ih, pow_succ']

/-- `F` is finite-dimensional over every Frobenius pullback `F_n` when `F / K` is a geometrically
reduced algebraic function field of prime characteristic `p`. -/
theorem finiteDimensional_frobeniusPullback [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (n : ℕ) :
    FiniteDimensional (frobeniusPullback K F p n) F :=
  Module.finite_of_finrank_pos (by
    rw [finrank_frobeniusPullback p hF n]
    exact pow_pos (Fact.out : p.Prime).pos n)

/-- Each consecutive step `F_n / F_{n+1}` in the Frobenius pullback tower has degree `p`. -/
theorem relfinrank_frobeniusPullback_succ [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (n : ℕ) :
    IntermediateField.relfinrank (frobeniusPullback K F p (n + 1))
      (frobeniusPullback K F p n) = p := by
  have hle : frobeniusPullback K F p (n + 1) ≤ frobeniusPullback K F p n :=
    frobeniusPullback_antitone K F p (Nat.le_succ n)
  have hmul := IntermediateField.relfinrank_mul_finrank_top hle
  rw [finrank_frobeniusPullback p hF n, finrank_frobeniusPullback p hF (n + 1), pow_succ'] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) hmul

/-- Each consecutive step `F_n / F_{n+1}` has `Module.finrank F_{n+1} F_n = p`. -/
theorem finrank_frobeniusPullback_succ [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (n : ℕ) :
    Module.finrank (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) = p := by
  have hmul := Module.finrank_mul_finrank (frobeniusPullback K F p (n + 1))
    (frobeniusPullback K F p n) F
  rw [finrank_frobeniusPullback p hF n, finrank_frobeniusPullback p hF (n + 1), pow_succ'] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) hmul

end Degree

end FrobeniusPullback

/-! ### Inverse-Frobenius constant extensions `K^{p^{-n}}` and `F^{(n)} = F · K^{p^{-n}}` -/

section InvFrobField

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The `n`-th inverse-Frobenius field `K^{p^{-n}}` inside `PerfectClosure K p`: the elements
whose `p ^ n`-th power lies in the image of `K`. -/
def invFrobField (n : ℕ) : IntermediateField K (PerfectClosure K p) :=
  ((PerfectClosure.of K p).fieldRange.comap
    (iterateFrobenius (PerfectClosure K p) p n)).toIntermediateField fun c ↦ by
      change (PerfectClosure.of K p c) ^ p ^ n ∈ (PerfectClosure.of K p).fieldRange
      exact ⟨c ^ p ^ n, map_pow (PerfectClosure.of K p) c _⟩

/-- Membership characterization for `TauCeti.invFrobField`. -/
@[simp]
theorem mem_invFrobField (n : ℕ) (c : PerfectClosure K p) :
    c ∈ invFrobField K p n ↔ c ^ p ^ n ∈ (PerfectClosure.of K p).fieldRange :=
  Iff.rfl

/-- An element `PerfectClosure.mk K p (n, a)` lies in `K^{p^{-n}}`. -/
theorem mk_mem_invFrobField (n : ℕ) (a : K) :
    PerfectClosure.mk K p (n, a) ∈ invFrobField K p n := by
  rw [mem_invFrobField, ← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]
  exact ⟨a, rfl⟩

/-- The `0`-th inverse-Frobenius field `K^{p^0}` is `K` itself (`⊥`). -/
@[simp]
theorem invFrobField_zero : invFrobField K p 0 = ⊥ := by
  ext c
  rw [mem_invFrobField, pow_zero, pow_one, IntermediateField.mem_bot]
  rfl

/-- The inverse-Frobenius subfields form a monotone chain `K = K^{p^0} ≤ K^{p^{-1}} ≤ ⋯`. -/
theorem invFrobField_mono : Monotone (invFrobField K p) := by
  intro m n hmn c hc
  rw [mem_invFrobField] at hc ⊢
  obtain ⟨a, ha⟩ := hc
  refine ⟨a ^ p ^ (n - m), ?_⟩
  rw [map_pow, ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hmn]

/-- Every inverse-Frobenius field `K^{p^{-n}}` is purely inseparable over `K`. -/
instance isPurelyInseparable_invFrobField (n : ℕ) :
    IsPurelyInseparable K (invFrobField K p n) := by
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro c
  obtain ⟨a, ha⟩ := (mem_invFrobField K p n c.1).mp c.2
  refine ⟨n, a, Subtype.ext ?_⟩
  simpa only [SubmonoidClass.coe_pow, IntermediateField.coe_algebraMap_apply,
    PerfectClosure.algebraMap_eq_of] using ha

private theorem of_invFrobField_aux (n : ℕ) (c : invFrobField K p n) :
    PerfectClosure.of K p
        ((PerfectClosure.of K p).rangeRestrictFieldEquiv.symm ⟨c.1 ^ p ^ n, c.2⟩) =
      (c : PerfectClosure K p) ^ p ^ n := by
  have h := congrArg Subtype.val
    ((PerfectClosure.of K p).rangeRestrictFieldEquiv.apply_symm_apply ⟨c.1 ^ p ^ n, c.2⟩)
  exact (RingHom.rangeRestrictFieldEquiv_apply_coe (PerfectClosure.of K p) _).symm.trans h

/-- The `n`-th Frobenius ring isomorphism `K^{p^{-n}} ≃+* K` sending `c` to the unique `a ∈ K`
with `PerfectClosure.of K p a = c ^ p ^ n`. -/
def invFrobFieldEquiv (n : ℕ) : invFrobField K p n ≃+* K where
  toFun c :=
    (PerfectClosure.of K p).rangeRestrictFieldEquiv.symm
      ⟨(c : PerfectClosure K p) ^ p ^ n, c.2⟩
  invFun a := ⟨PerfectClosure.mk K p (n, a), mk_mem_invFrobField K p n a⟩
  left_inv c := Subtype.ext <| (injective_frobenius (PerfectClosure K p) p).iterate n <| by
    rw [PerfectClosure.iterate_frobenius_mk, iterate_frobenius, of_invFrobField_aux]
  right_inv a := (PerfectClosure.of K p).injective <| by
    simpa only [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk] using
      of_invFrobField_aux K p n ⟨PerfectClosure.mk K p (n, a), mk_mem_invFrobField K p n a⟩
  map_mul' x y := (PerfectClosure.of K p).injective <| by
    rw [map_mul, of_invFrobField_aux, of_invFrobField_aux, of_invFrobField_aux,
      MulMemClass.coe_mul, mul_pow]
  map_add' x y := (PerfectClosure.of K p).injective <| by
    rw [map_add, of_invFrobField_aux, of_invFrobField_aux, of_invFrobField_aux,
      AddMemClass.coe_add, add_pow_char_pow]

/-- Defining equation of `TauCeti.invFrobFieldEquiv`:
`PerfectClosure.of K p (invFrobFieldEquiv K p n c) = c ^ p ^ n`. -/
@[simp]
theorem of_invFrobFieldEquiv (n : ℕ) (c : invFrobField K p n) :
    PerfectClosure.of K p (invFrobFieldEquiv K p n c) = (c : PerfectClosure K p) ^ p ^ n :=
  of_invFrobField_aux K p n c

/-- Explicit inverse formula for `TauCeti.invFrobFieldEquiv`. -/
@[simp]
theorem coe_invFrobFieldEquiv_symm (n : ℕ) (a : K) :
    ((invFrobFieldEquiv K p n).symm a : PerfectClosure K p) = PerfectClosure.mk K p (n, a) :=
  rfl

/-- On elements of `K`, `invFrobFieldEquiv K p n` acts as the `n`-th Frobenius `a ↦ a ^ p ^ n`. -/
@[simp]
theorem invFrobFieldEquiv_algebraMap (n : ℕ) (a : K) :
    invFrobFieldEquiv K p n (algebraMap K (invFrobField K p n) a) = a ^ p ^ n := by
  apply (PerfectClosure.of K p).injective
  rw [of_invFrobFieldEquiv, map_pow]
  rfl

end InvFrobField

section FrobConstantExt

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

/-- The canonical ring homomorphism `PerfectClosure K p →+* PerfectClosure F p` lifted from
`K → F → PerfectClosure F p`. -/
def perfectClosureMap : PerfectClosure K p →+* PerfectClosure F p :=
  PerfectClosure.lift K p (PerfectClosure F p) ((PerfectClosure.of F p).comp (algebraMap K F))

/-- `TauCeti.perfectClosureMap` sends `PerfectClosure.of K p c` to
`PerfectClosure.of F p (algebraMap K F c)`. -/
@[simp]
theorem perfectClosureMap_of (c : K) :
    perfectClosureMap K F p (PerfectClosure.of K p c) =
      PerfectClosure.of F p (algebraMap K F c) := by
  change (PerfectClosure.lift K p (PerfectClosure F p)).symm
      (PerfectClosure.lift K p (PerfectClosure F p)
        ((PerfectClosure.of F p).comp (algebraMap K F))) c = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- `TauCeti.perfectClosureMap` sends `PerfectClosure.mk K p (n, c)` to
`PerfectClosure.mk F p (n, algebraMap K F c)`. -/
@[simp]
theorem perfectClosureMap_mk (n : ℕ) (c : K) :
    perfectClosureMap K F p (PerfectClosure.mk K p (n, c)) =
      PerfectClosure.mk F p (n, algebraMap K F c) := by
  apply (injective_frobenius (PerfectClosure F p) p).iterate n
  rw [← (perfectClosureMap K F p).map_iterate_frobenius,
    PerfectClosure.iterate_frobenius_mk, PerfectClosure.iterate_frobenius_mk,
    perfectClosureMap_of]

/-- Canonical `K^{p^{-n}}`-algebra structure on `PerfectClosure F p`, obtained by restricting
`TauCeti.perfectClosureMap` to `invFrobField K p n`. -/
@[instance_reducible]
def invFrobFieldAlgebraPerfectClosure (n : ℕ) :
    Algebra (invFrobField K p n) (PerfectClosure F p) :=
  ((perfectClosureMap K F p).comp (invFrobField K p n).val.toRingHom).toAlgebra

attribute [local instance] invFrobFieldAlgebraPerfectClosure

/-- The `n`-th inverse-Frobenius constant field extension `F^{(n)} = F · K^{p^{-n}}`, realized as
an intermediate field of `PerfectClosure F p / F`. -/
def frobConstantExt (n : ℕ) : IntermediateField F (PerfectClosure F p) :=
  constantCompositum F (invFrobField K p n) (PerfectClosure F p)

/-- Definitional formula for `TauCeti.frobConstantExt`. -/
theorem frobConstantExt_def (n : ℕ) :
    frobConstantExt K F p n =
      let _ := invFrobFieldAlgebraPerfectClosure K F p n
      constantCompositum F (invFrobField K p n) (PerfectClosure F p) :=
  rfl

/-- Canonical `K^{p^{-n}}`-algebra structure on `F^{(n)} = F · K^{p^{-n}}`. -/
instance instAlgebraInvFrobFieldFrobConstantExt (n : ℕ) :
    Algebra (invFrobField K p n) (frobConstantExt K F p n) :=
  constantCompositumAlgebra F (invFrobField K p n) (PerfectClosure F p)

/-- Canonical `K`-algebra structure on `F^{(n)}`, factoring through `K → F → F^{(n)}`. -/
instance instAlgebraBaseFrobConstantExt (n : ℕ) :
    Algebra K (frobConstantExt K F p n) :=
  Algebra.compHom (frobConstantExt K F p n) (algebraMap K F)

/-- `K → F → F^{(n)}` forms a scalar tower. -/
instance isScalarTower_base_frobConstantExt (n : ℕ) :
    IsScalarTower K F (frobConstantExt K F p n) :=
  IsScalarTower.of_compHom K F (frobConstantExt K F p n)

/-- `K → K^{p^{-n}} → F^{(n)}` forms a scalar tower. -/
instance isScalarTower_base_invFrobField_frobConstantExt (n : ℕ) :
    IsScalarTower K (invFrobField K p n) (frobConstantExt K F p n) :=
  .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change PerfectClosure.of F p (algebraMap K F c) =
      perfectClosureMap K F p (PerfectClosure.of K p c)
    exact (perfectClosureMap_of K F p c).symm

/-- `F^{(n)}` is the compositum of `F` and `K^{p^{-n}}` inside `F^{(n)}`. -/
theorem constantCompositum_frobConstantExt_eq_top (n : ℕ) :
    constantCompositum F (invFrobField K p n) (frobConstantExt K F p n) = ⊤ := by
  have : IsScalarTower (invFrobField K p n) (frobConstantExt K F p n) (PerfectClosure F p) :=
    isScalarTower_constantCompositum F (invFrobField K p n) (PerfectClosure F p)
  exact (constantCompositum_eq_top_iff F (invFrobField K p n) (PerfectClosure F p)
    (frobConstantExt K F p n)).mpr rfl

/-- `F^{(n)}` is purely inseparable over `F`. -/
instance isPurelyInseparable_frobConstantExt (n : ℕ) :
    IsPurelyInseparable F (frobConstantExt K F p n) :=
  isPurelyInseparable_of_constantCompositum_eq_top (k := K)
    (constantCompositum_frobConstantExt_eq_top K F p n)

/-- `F^{(n)}` is algebraic over `F`. -/
instance isAlgebraic_frobConstantExt (n : ℕ) :
    Algebra.IsAlgebraic F (frobConstantExt K F p n) :=
  IsPurelyInseparable.isAlgebraic _ _

/-- `F^{(0)} = F` (`⊥` as an intermediate field of `PerfectClosure F p / F`). -/
@[simp]
theorem frobConstantExt_zero : frobConstantExt K F p 0 = ⊥ := by
  rw [frobConstantExt_def]
  let _ := invFrobFieldAlgebraPerfectClosure K F p 0
  refine le_antisymm ((constantCompositum_le_iff F (invFrobField K p 0) (PerfectClosure F p)).mpr
    fun c ↦ ?_) bot_le
  have hc : c.1 ∈ (⊥ : IntermediateField K (PerfectClosure K p)) :=
    (invFrobField_zero K p) ▸ c.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hc
  rw [IntermediateField.mem_bot]
  refine ⟨algebraMap K F a, ?_⟩
  change PerfectClosure.of F p (algebraMap K F a) = perfectClosureMap K F p c.1
  rw [← ha]
  exact (perfectClosureMap_of K F p a).symm

/-- The inverse-Frobenius constant extensions form a monotone chain `F = F^{(0)} ≤ F^{(1)} ≤ ⋯`. -/
theorem frobConstantExt_mono : Monotone (frobConstantExt K F p) := by
  intro m n hmn
  let _ := invFrobFieldAlgebraPerfectClosure K F p m
  let _ := invFrobFieldAlgebraPerfectClosure K F p n
  rw [frobConstantExt_def, constantCompositum_le_iff]
  intro c
  exact algebraMap_mem_constantCompositum F (invFrobField K p n) (PerfectClosure F p)
    ⟨c.1, invFrobField_mono K p hmn c.2⟩

/-- `F^{(n)}` embeds into `F^{(n+1)}` as an `F`-algebra. -/
instance instAlgebraFrobConstantExtSucc (n : ℕ) :
    Algebra (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) :=
  (IntermediateField.inclusion (frobConstantExt_mono K F p (Nat.le_succ n))).toAlgebra

/-- `F → F^{(n)} → F^{(n+1)}` forms a scalar tower. -/
instance isScalarTower_frobConstantExt_succ (n : ℕ) :
    IsScalarTower F (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- `K → F^{(n)} → F^{(n+1)}` forms a scalar tower. -/
instance isScalarTower_base_frobConstantExt_succ (n : ℕ) :
    IsScalarTower K (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- `K^{p^{-n}}` embeds into `K^{p^{-(n+1)}}`. -/
instance instAlgebraInvFrobFieldSucc (n : ℕ) :
    Algebra (invFrobField K p n) (invFrobField K p (n + 1)) :=
  (IntermediateField.inclusion (invFrobField_mono K p (Nat.le_succ n))).toAlgebra

/-- `K^{p^{-n}}` acts on `F^{(n+1)}` via `K^{p^{-n}} ⊆ K^{p^{-(n+1)}}`. -/
instance instAlgebraInvFrobFieldFrobConstantExtSucc (n : ℕ) :
    Algebra (invFrobField K p n) (frobConstantExt K F p (n + 1)) :=
  Algebra.compHom (frobConstantExt K F p (n + 1))
    (algebraMap (invFrobField K p n) (invFrobField K p (n + 1)))

/-- `K^{p^{-n}} → K^{p^{-(n+1)}} → F^{(n+1)}` forms a scalar tower. -/
instance isScalarTower_invFrobField_succ_frobConstantExt (n : ℕ) :
    IsScalarTower (invFrobField K p n) (invFrobField K p (n + 1))
      (frobConstantExt K F p (n + 1)) :=
  IsScalarTower.of_compHom (invFrobField K p n) (invFrobField K p (n + 1))
    (frobConstantExt K F p (n + 1))

/-- `K^{p^{-n}} → F^{(n)} → F^{(n+1)}` forms a scalar tower. -/
instance isScalarTower_invFrobField_frobConstantExt_succ (n : ℕ) :
    IsScalarTower (invFrobField K p n) (frobConstantExt K F p n)
      (frobConstantExt K F p (n + 1)) :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- `F^{(n+1)}` is purely inseparable over `F^{(n)}`. -/
instance isPurelyInseparable_frobConstantExt_succ (n : ℕ) :
    IsPurelyInseparable (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) :=
  IsPurelyInseparable.tower_top F (frobConstantExt K F p n) (frobConstantExt K F p (n + 1))

/-- `F^{(n+1)}` is algebraic over `F^{(n)}`. -/
instance isAlgebraic_frobConstantExt_succ (n : ℕ) :
    Algebra.IsAlgebraic (frobConstantExt K F p n) (frobConstantExt K F p (n + 1)) :=
  IsPurelyInseparable.isAlgebraic _ _

/-- Every element `z` of `F^{(n)}` has its `p ^ n`-th power in the image of `F_n` inside
`PerfectClosure F p`. -/
theorem pow_mem_map_frobeniusPullback_of_mem_frobConstantExt (n : ℕ)
    {z : PerfectClosure F p} (hz : z ∈ frobConstantExt K F p n) :
    z ^ p ^ n ∈ (frobeniusPullback K F p n).toSubfield.map (PerfectClosure.of F p) := by
  let S : Subfield (PerfectClosure F p) :=
    ((frobeniusPullback K F p n).toSubfield.map (PerfectClosure.of F p)).comap
      (iterateFrobenius (PerfectClosure F p) p n)
  let E : IntermediateField F (PerfectClosure F p) := S.toIntermediateField fun x ↦ by
    change (PerfectClosure.of F p x) ^ p ^ n ∈
      (frobeniusPullback K F p n).toSubfield.map (PerfectClosure.of F p)
    rw [← map_pow]
    exact ⟨x ^ p ^ n, pow_mem_frobeniusPullback K F p n x, rfl⟩
  have hle : frobConstantExt K F p n ≤ E := by
    rw [frobConstantExt_def, constantCompositum_le_iff]
    rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := (mem_invFrobField K p n c).mp hc
    refine ⟨algebraMap K F a, (frobeniusPullback K F p n).algebraMap_mem a, ?_⟩
    change PerfectClosure.of F p (algebraMap K F a) = (perfectClosureMap K F p c) ^ p ^ n
    rw [← perfectClosureMap_of K F p a, ha, map_pow]
  exact hle hz

/-- Every element of `F_n = K · F^{p^n}` is the `p ^ n`-th power of an element of
`F^{(n)} = F · K^{p^{-n}}`. -/
theorem mem_frobConstantExt_of_pow_mem_frobeniusPullback (n : ℕ)
    {y : F} (hy : y ∈ frobeniusPullback K F p n) :
    PerfectClosure.mk F p (n, y) ∈ frobConstantExt K F p n := by
  let e := iterateFrobeniusEquiv (PerfectClosure F p) p n
  have he_mk (w : F) : e.symm (PerfectClosure.of F p w) = PerfectClosure.mk F p (n, w) :=
    e.injective <| by
      rw [RingEquiv.apply_symm_apply, coe_iterateFrobeniusEquiv, iterateFrobenius_def,
        ← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]
  let T : Subfield F :=
    (frobConstantExt K F p n).toSubfield.comap (e.symm.toRingHom.comp (PerfectClosure.of F p))
  let E : IntermediateField K F := T.toIntermediateField fun c ↦ by
    change e.symm (PerfectClosure.of F p (algebraMap K F c)) ∈ frobConstantExt K F p n
    rw [he_mk, ← perfectClosureMap_mk]
    exact algebraMap_mem_constantCompositum F (invFrobField K p n) (PerfectClosure F p)
      ⟨PerfectClosure.mk K p (n, c), mk_mem_invFrobField K p n c⟩
  have hle : frobeniusPullback K F p n ≤ E := by
    rw [frobeniusPullback_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    change e.symm (PerfectClosure.of F p (z ^ p ^ n)) ∈ frobConstantExt K F p n
    have hz : e.symm (PerfectClosure.of F p (z ^ p ^ n)) = PerfectClosure.of F p z :=
      e.injective <| by
        rw [RingEquiv.apply_symm_apply, coe_iterateFrobeniusEquiv, iterateFrobenius_def, map_pow]
    rw [hz]
    exact (frobConstantExt K F p n).algebraMap_mem z
  have hyT : e.symm (PerfectClosure.of F p y) ∈ frobConstantExt K F p n := hle hy
  rwa [he_mk y] at hyT

/-- The **explicit `n`-th Frobenius isomorphism** `F^{(n)} ≃+* F_n` sending `z ∈ F · K^{p^{-n}}`
to the unique element `y ∈ F_n` such that `PerfectClosure.of F p y = z ^ p ^ n`. -/
def frobConstantExtEquiv (n : ℕ) :
    frobConstantExt K F p n ≃+* frobeniusPullback K F p n where
  toFun z :=
    let h := pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n z.2
    ⟨h.choose, h.choose_spec.1⟩
  invFun y := ⟨PerfectClosure.mk F p (n, y.1),
    mem_frobConstantExt_of_pow_mem_frobeniusPullback K F p n y.2⟩
  left_inv z := Subtype.ext <| (injective_frobenius (PerfectClosure F p) p).iterate n <| by
    rw [PerfectClosure.iterate_frobenius_mk, iterate_frobenius]
    exact (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n z.2).choose_spec.2
  right_inv y := Subtype.ext <| (PerfectClosure.of F p).injective <| by
    have h := (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n
      (mem_frobConstantExt_of_pow_mem_frobeniusPullback K F p n y.2)).choose_spec.2
    rw [h, ← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]
  map_mul' x y := Subtype.ext <| (PerfectClosure.of F p).injective <| by
    have hx := (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n x.2).choose_spec.2
    have hy := (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n y.2).choose_spec.2
    have hxy :=
      (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n (x * y).2).choose_spec.2
    change PerfectClosure.of F p _ = PerfectClosure.of F p (_ * _)
    rw [map_mul, hx, hy, hxy, MulMemClass.coe_mul, mul_pow]
  map_add' x y := Subtype.ext <| (PerfectClosure.of F p).injective <| by
    have hx := (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n x.2).choose_spec.2
    have hy := (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n y.2).choose_spec.2
    have hxy :=
      (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n (x + y).2).choose_spec.2
    change PerfectClosure.of F p _ = PerfectClosure.of F p (_ + _)
    rw [map_add, hx, hy, hxy, AddMemClass.coe_add, add_pow_char_pow]

/-- Defining property of `TauCeti.frobConstantExtEquiv`: raising `z ∈ F^{(n)}` to the `p ^ n`-th
power in `PerfectClosure F p` gives `PerfectClosure.of F p (frobConstantExtEquiv K F p n z)`. -/
@[simp]
theorem of_frobConstantExtEquiv (n : ℕ) (z : frobConstantExt K F p n) :
    PerfectClosure.of F p (frobConstantExtEquiv K F p n z : F) = (z : PerfectClosure F p) ^ p ^ n :=
  (pow_mem_map_frobeniusPullback_of_mem_frobConstantExt K F p n z.2).choose_spec.2

/-- Explicit inverse formula for `TauCeti.frobConstantExtEquiv`. -/
@[simp]
theorem coe_frobConstantExtEquiv_symm (n : ℕ) (y : frobeniusPullback K F p n) :
    ((frobConstantExtEquiv K F p n).symm y : PerfectClosure F p) =
      PerfectClosure.mk F p (n, (y : F)) :=
  rfl

/-- `TauCeti.frobConstantExtEquiv` intertwines `invFrobFieldEquiv : K^{p^{-n}} ≃+* K` on the
constant fields. -/
theorem frobConstantExtEquiv_algebraMap_invFrobField (n : ℕ) (c : invFrobField K p n) :
    frobConstantExtEquiv K F p n (algebraMap (invFrobField K p n) (frobConstantExt K F p n) c) =
      algebraMap K (frobeniusPullback K F p n) (invFrobFieldEquiv K p n c) := by
  apply Subtype.ext
  apply (PerfectClosure.of F p).injective
  rw [of_frobConstantExtEquiv, IntermediateField.coe_algebraMap_apply, ← perfectClosureMap_of,
    of_invFrobFieldEquiv, map_pow]
  rfl

/-- On elements of `F`, `frobConstantExtEquiv K F p n` sends `z ∈ F` to `z ^ p ^ n ∈ F_n`. -/
@[simp]
theorem coe_frobConstantExtEquiv_algebraMap (n : ℕ) (z : F) :
    (frobConstantExtEquiv K F p n (algebraMap F (frobConstantExt K F p n) z) : F) = z ^ p ^ n := by
  apply (PerfectClosure.of F p).injective
  rw [of_frobConstantExtEquiv, map_pow]
  rfl

/-- `F^{(n)} / K^{p^{-n}}` is an algebraic function field of one variable whenever `F / K` is. -/
theorem isFunctionField_frobConstantExt (hF : IsFunctionField K F) (n : ℕ) :
    IsFunctionField (invFrobField K p n) (frobConstantExt K F p n) :=
  hF.of_constantCompositum_eq_top (constantCompositum_frobConstantExt_eq_top K F p n)

/-- The genus of the inverse-Frobenius constant field extension `F^{(n)} / K^{p^{-n}}` equals
the genus of the `n`-th Frobenius pullback `F_n / K`. -/
theorem genus_frobConstantExt (n : ℕ) :
    genus (invFrobField K p n) (frobConstantExt K F p n) =
      genus K (frobeniusPullback K F p n) :=
  (genus_eq_of_ringEquiv (invFrobFieldEquiv K p n) (frobConstantExtEquiv K F p n)
    (frobConstantExtEquiv_algebraMap_invFrobField K F p n)).symm

end FrobConstantExt

end FunctionField

/-! ### Restricted places `P_n`, extended places `P^{(n)}`, and ramification identities -/

namespace TauCeti.Place

open FunctionField

section FrobeniusPlaces

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The restriction `P_n` of a place `P` of `F / K` to the `n`-th Frobenius pullback
`F_n = K · F^{p^n}`. -/
def restrictFrob (P : Place K F) (n : ℕ) : Place K (frobeniusPullback K F p n) :=
  P.restrict K (frobeniusPullback K F p n)

/-- Definitional formula for `TauCeti.Place.restrictFrob`. -/
theorem restrictFrob_def (P : Place K F) (n : ℕ) :
    P.restrictFrob p n = P.restrict K (frobeniusPullback K F p n) :=
  rfl

/-- The relative residue degree `f(P_n | P_{n+1})` of each Frobenius pullback step lies in
`{1, p}`. -/
theorem relativeDegree_restrictFrob_succ_mem [Algebra.IsGeometricallyReduced K F]
    (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    relativeDegree K (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n) ∈ ({1, p} : Set ℕ) := by
  have hfin : Module.finrank (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) = p :=
    finrank_frobeniusPullback_succ p hF n
  have : FiniteDimensional (frobeniusPullback K F p (n + 1)) (frobeniusPullback K F p n) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact (Fact.out : p.Prime).pos)
  have hfund := ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K
    (frobeniusPullback K F p (n + 1))
    (isFunctionField_frobeniusPullback p hF (n + 1)) (P.restrictFrob p n)
  rw [hfin] at hfund
  have hdvd : relativeDegree K (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n) ∣ p :=
    ⟨ramificationIdx (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n),
      by rw [mul_comm, hfund]⟩
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exact Or.inl h1
  · exact Or.inr hp

/-- The separable degree of the residue field over `K` is invariant under Frobenius pullback:
`[κ(P_n) : K]_s = [κ(P) : K]_s`. -/
theorem finSepDegree_residueField_restrictFrob (P : Place K F) (n : ℕ) :
    Field.finSepDegree K (P.restrictFrob p n).ResidueField =
      Field.finSepDegree K P.ResidueField := by
  rw [restrictFrob_def]
  have : IsScalarTower K (P.restrict K (frobeniusPullback K F p n)).integers P.integers :=
    .of_algebraMap_eq fun c ↦ Subtype.ext rfl
  have : IsScalarTower K (P.restrict K (frobeniusPullback K F p n)).ResidueField P.ResidueField :=
    .of_algebraMap_eq fun c ↦ by
      rw [algebraMap_residueField (R := K), algebraMap_residueField (R := K),
        IsLocalRing.ResidueField.algebraMap_residue]
      rfl
  have : IsPurelyInseparable (P.restrict K (frobeniusPullback K F p n)).ResidueField
      P.ResidueField :=
    isPurelyInseparable_residueField P
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic
    K (P.restrict K (frobeniusPullback K F p n)).ResidueField P.ResidueField
  rw [IsPurelyInseparable.finSepDegree_eq_one
      (P.restrict K (frobeniusPullback K F p n)).ResidueField P.ResidueField,
    mul_one] at hmul
  exact hmul

variable [CharP K p]

/-- The unique extension `P^{(n)}` of a place `P` of `F / K` to the purely inseparable constant
field extension `F^{(n)} / K^{p^{-n}}`. -/
def extendFrob (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    Place (invFrobField K p n) (frobConstantExt K F p n) :=
  (Equiv.ofBijective (fun Q : Place (invFrobField K p n) (frobConstantExt K F p n) ↦
    Q.restrict K F)
    (restrict_bijective_of_isPurelyInseparable K F
      (isFunctionField_frobConstantExt K F p hF n))).symm P

/-- The extended place `P^{(n)}` restricts to `P` on `F / K`. -/
@[simp]
theorem restrict_extendFrob (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    (P.extendFrob p hF n).restrict K F = P :=
  (Equiv.ofBijective _
    (restrict_bijective_of_isPurelyInseparable K F
      (isFunctionField_frobConstantExt K F p hF n))).apply_symm_apply P

/-- Uniqueness of the extended place `P^{(n)}`: any place of `F^{(n)} / K^{p^{-n}}` lying over `P`
equals `P.extendFrob p hF n`. -/
theorem eq_extendFrob_of_restrict_eq (hF : IsFunctionField K F) {P : Place K F} {n : ℕ}
    {Q : Place (invFrobField K p n) (frobConstantExt K F p n)} (hQ : Q.restrict K F = P) :
    Q = P.extendFrob p hF n :=
  restrict_injective_of_isPurelyInseparable K F (hQ.trans (restrict_extendFrob p hF P n).symm)

/-- Restriction of `P^{(n+1)}` to `F^{(n)}` is `P^{(n)}`. -/
@[simp]
theorem restrict_extendFrob_succ (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    (P.extendFrob p hF (n + 1)).restrict (invFrobField K p n) (frobConstantExt K F p n) =
      P.extendFrob p hF n := by
  apply eq_extendFrob_of_restrict_eq p hF
  rw [restrict_restrict, restrict_extendFrob]

/-- **The `n`-th Frobenius isomorphism `F^{(n)} ≃+* F_n` carries `P^{(n)}` to `P_n`.** -/
theorem map_extendFrob_eq_restrictFrob (hF : IsFunctionField K F) (P : Place K F) (n : ℕ) :
    equivOfRingEquiv (invFrobFieldEquiv K p n) (frobConstantExtEquiv K F p n)
        (frobConstantExtEquiv_algebraMap_invFrobField K F p n) (P.extendFrob p hF n) =
      P.restrictFrob p n := by
  rw [restrictFrob_def, eq_comm, restrict_eq_iff_integers_le]
  intro y hy
  -- `y ∈ 𝒪_{Q} ↔ τ⁻¹(y) ∈ 𝒪_{P^{(n)}} ↔ (τ⁻¹(y))^{p^n} ∈ 𝒪_{P^{(n)}} ↔ y ∈ 𝒪_P`.
  have hyQ : (frobConstantExtEquiv K F p n).symm y ∈ (P.extendFrob p hF n).integers := by
    rw [mem_integers_iff, valuation_equivOfRingEquiv] at hy
    exact (P.extendFrob p hF n).mem_integers_iff.mpr hy
  have hpow : ((frobConstantExtEquiv K F p n).symm y) ^ p ^ n ∈ (P.extendFrob p hF n).integers :=
    Subring.pow_mem _ hyQ _
  have heq : ((frobConstantExtEquiv K F p n).symm y) ^ p ^ n =
      algebraMap F (frobConstantExt K F p n) (y : F) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, coe_frobConstantExtEquiv_symm, ← iterate_frobenius,
      PerfectClosure.iterate_frobenius_mk]
    rfl
  rw [heq, ← mem_integers_restrict_iff K F, restrict_extendFrob] at hpow
  exact hpow

/-- The degree of the extended place `P^{(n)}` equals the degree of the restricted place `P_n`. -/
theorem degree_extendFrob_eq_degree_restrictFrob (hF : IsFunctionField K F)
    (P : Place K F) (n : ℕ) :
    (P.extendFrob p hF n).degree = (P.restrictFrob p n).degree := by
  rw [← map_extendFrob_eq_restrictFrob p hF P n, degree_equivOfRingEquiv]

/-- **Ramification-index product identity**:
`e(P^{(n)} | P) · e(P | P_n) = p ^ n` for every place `P` of `F / K`. -/
theorem ramificationIdx_extendFrob_mul_restrictFrob (hF : IsFunctionField K F)
    (P : Place K F) (n : ℕ) :
    ramificationIdx F (P.extendFrob p hF n) *
        ramificationIdx (frobeniusPullback K F p n) P = p ^ n := by
  have hord : ∀ y : frobeniusPullback K F p n,
      (P.extendFrob p hF n).ord (algebraMap F (frobConstantExt K F p n) (y : F)) =
        ((p ^ n : ℕ) : ℤ) * (P.restrictFrob p n).ord y := by
    intro y
    have hpow : algebraMap F (frobConstantExt K F p n) (y : F) =
        ((frobConstantExtEquiv K F p n).symm y) ^ p ^ n := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, coe_frobConstantExtEquiv_symm, ← iterate_frobenius,
        PerfectClosure.iterate_frobenius_mk]
      rfl
    rw [hpow, Place.ord_pow, ← map_extendFrob_eq_restrictFrob p hF P n, ord_equivOfRingEquiv]
  obtain ⟨y, hy⟩ := (P.restrictFrob p n).ord_surjective 1
  have h1 := hord y
  rw [ord_algebraMap_restrict K F (P.extendFrob p hF n) (y : F),
    restrict_extendFrob p hF P n] at h1
  change (ramificationIdx F (P.extendFrob p hF n) : ℤ) *
      P.ord (algebraMap (frobeniusPullback K F p n) F y) = _ at h1
  rw [ord_algebraMap_restrict K (frobeniusPullback K F p n) P y] at h1
  change (ramificationIdx F (P.extendFrob p hF n) : ℤ) *
      ((ramificationIdx (frobeniusPullback K F p n) P : ℤ) * (P.restrictFrob p n).ord y) =
    ((p ^ n : ℕ) : ℤ) * (P.restrictFrob p n).ord y at h1
  rw [hy, mul_one, mul_one] at h1
  exact_mod_cast h1

/-- **Consecutive ramification-index product identity**:
`e(P^{(n+1)} | P^{(n)}) · e(P_n | P_{n+1}) = p` for every `n : ℕ`. -/
theorem ramificationIdx_extendFrob_succ_mul_restrictFrob_succ (hF : IsFunctionField K F)
    (P : Place K F) (n : ℕ) :
    ramificationIdx (frobConstantExt K F p n) (P.extendFrob p hF (n + 1)) *
        ramificationIdx (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n) = p := by
  have h1 := ramificationIdx_extendFrob_mul_restrictFrob p hF P n
  have h2 := ramificationIdx_extendFrob_mul_restrictFrob p hF P (n + 1)
  have ht1 : ramificationIdx F (P.extendFrob p hF (n + 1)) =
      ramificationIdx (frobConstantExt K F p n) (P.extendFrob p hF (n + 1)) *
        ramificationIdx F (P.extendFrob p hF n) := by
    have h := ramificationIdx_restrict_mul (F₀ := F) (k₁ := invFrobField K p n)
      (F₁ := frobConstantExt K F p n) (P.extendFrob p hF (n + 1))
    rwa [restrict_extendFrob_succ] at h
  have ht2 : ramificationIdx (frobeniusPullback K F p (n + 1)) P =
      ramificationIdx (frobeniusPullback K F p n) P *
        ramificationIdx (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n) :=
    ramificationIdx_restrict_mul (F₀ := frobeniusPullback K F p (n + 1))
      (k₁ := K) (F₁ := frobeniusPullback K F p n) P
  rw [ht1, ht2] at h2
  have hmul : (ramificationIdx (frobConstantExt K F p n) (P.extendFrob p hF (n + 1)) *
        ramificationIdx (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n)) *
      (ramificationIdx F (P.extendFrob p hF n) *
        ramificationIdx (frobeniusPullback K F p n) P) = p * p ^ n := by
    calc _ = (ramificationIdx (frobConstantExt K F p n) (P.extendFrob p hF (n + 1)) *
            ramificationIdx F (P.extendFrob p hF n)) *
          (ramificationIdx (frobeniusPullback K F p n) P *
            ramificationIdx (frobeniusPullback K F p (n + 1)) (P.restrictFrob p n)) := by ring
      _ = p ^ (n + 1) := h2
      _ = p * p ^ n := pow_succ' p n
  rw [h1] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) hmul

end FrobeniusPlaces

end TauCeti.Place

/-! ### Concrete `[Nontrivial]` witnesses -/

namespace FunctionField

open TauCeti

section Witnesses

/-- Over the imperfect characteristic-`2` field `K = 𝔽₂(t)` (`RatFunc (ZMod 2)`) and the rational
function field `F = K(x)` (`RatFunc K`), the first Frobenius pullback `F_1 = K · F^2` has index
`2` in `F`. -/
theorem frobeniusPullback_ratFunc_zmod_two_finrank :
    let K := RatFunc (ZMod 2)
    let F := RatFunc K
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
    Module.finrank (frobeniusPullback K F 2 1) F = 2 := by
  intro K F _ _ _
  have : Algebra.IsGeometricallyReduced K F :=
    (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced K F).mp inferInstance
  exact finrank_frobeniusPullback_one 2 (IsFunctionField.ratFunc K)

/-- Over `K = 𝔽₂(t)` and `F = K(x)`, the first Frobenius pullback `F_1 = K · F^2` is a proper
subfield of `F`. -/
theorem frobeniusPullback_ratFunc_zmod_two_lt_top :
    let K := RatFunc (ZMod 2)
    let F := RatFunc K
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
    frobeniusPullback K F 2 1 < ⊤ := by
  intro K F _ _ _
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have h2 := frobeniusPullback_ratFunc_zmod_two_finrank
  dsimp only at h2
  rw [h, IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl] at h2
  omega

end Witnesses

end FunctionField
