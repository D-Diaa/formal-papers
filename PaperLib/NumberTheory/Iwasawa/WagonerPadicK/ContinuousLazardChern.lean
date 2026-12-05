/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Projective $p$-adic Congruence Towers and Continuous Lazard–Chern Invariants

Develops from first principles under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`) Wagoner's projective-system $p$-adic congruence tower on $\mathrm{GL}_n(\mathbb{Z}_p)$
(Wagoner 1976, *Springer Lecture Notes in Mathematics* **551**, pp. 241–248) together with Lazard's
continuous-to-analytic matrix Lie filtration and continuous determinant/trace invariants:

1. **Projective-System $p$-adic Congruence Tower**: `padicMatrixLevelHom`, `zmodMatrixTransHom`,
   `padicGlLevelHom`, `zmodGlTransHom`, `PadicGlThread`, `padicGlToThread`, `IsCoherentGlThread`,
   `coherentGlThreadSubgroup`, and Hausdorff injectivity `padicGlToThread_injective`.
2. **Principal Congruence Kernel $I + p^m M_n(\mathbb{Z}_p)$ Filtration**: `padicCongruenceKernel`,
   `mem_padicCongruenceKernel_iff_entry_dvd`, `iInf_padicCongruenceKernel_eq_bot`,
   `principalCongruenceUnit`, and bijective `padicPerturbationMatrix`.
3. **Abelian Congruence Quotients $M_n(\mathbb{F}_p)$ and Lazard Commutator Law**:
   `matrixLieBracket`, `gradedCongruenceHom`, `ker_gradedCongruenceHom_eq`,
   `gradedCongruenceQuotAddEquiv` (of cardinality $p^{n^2}$), and
   `gradedCongruenceHom_commutator_eq_lieBracket`.
4. **Lazard Lie Comparison Cocycles and $p$-adic Determinant Linearization**: `LazardLieCochain`,
   `trace_conj_gl_eq`, `lazardTraceOne`, `lazardCartanThree`
   (`lazardCartanThree_chevalley_cocycle`), `padicDetTowerHom`, and
   `det_principalCongruenceUnit_mod_two_m`.
5. **Concrete Ground Realizations at $p = 3, 5, 7$ and Non-Abelian Tower Sharpness**:
   explicit $2 \times 2$ matrix witnesses and `not_abelian_congruence_kernel_mod_cube`.
-/

public noncomputable section

open Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.WagonerPadicK.ContinuousLazardChern

/-! ### 1. Projective-System $p$-adic Matrix and $\mathrm{GL}_n$ Congruence Towers -/

/-- Level-$m$ congruence reduction ring homomorphism
$M_n(\mathbb{Z}_p) \to M_n(\mathbb{Z}/p^m\mathbb{Z})$ induced entrywise by `PadicInt.toZModPow m`
(`\label{def:clc-matrix-tower}`). -/
@[expose] def padicMatrixLevelHom (p n m : ℕ) [Fact p.Prime] :
    Matrix (Fin n) (Fin n) ℤ_[p] →+* Matrix (Fin n) (Fin n) (ZMod (p ^ m)) :=
  (PadicInt.toZModPow m).mapMatrix

/-- Entrywise evaluation of `padicMatrixLevelHom` (`\label{prop:clc-matrix-tower}`). -/
@[simp]
theorem padicMatrixLevelHom_apply (p n m : ℕ) [Fact p.Prime]
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) (i j : Fin n) :
    padicMatrixLevelHom p n m X i j = PadicInt.toZModPow m (X i j) :=
  rfl

/-- Transition ring homomorphism $M_n(\mathbb{Z}/p^m\mathbb{Z}) \to M_n(\mathbb{Z}/p^k\mathbb{Z})$
for $k \le m$ (`\label{def:clc-matrix-tower}`). -/
@[expose] def zmodMatrixTransHom (p n k m : ℕ) (hkm : k ≤ m) :
    Matrix (Fin n) (Fin n) (ZMod (p ^ m)) →+* Matrix (Fin n) (Fin n) (ZMod (p ^ k)) :=
  (ZMod.castHom (Nat.pow_dvd_pow p hkm) (ZMod (p ^ k))).mapMatrix

/-- Entrywise evaluation of `zmodMatrixTransHom` (`\label{prop:clc-matrix-tower}`). -/
@[simp]
theorem zmodMatrixTransHom_apply (p n k m : ℕ) (hkm : k ≤ m)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) (i j : Fin n) :
    zmodMatrixTransHom p n k m hkm A i j =
      ZMod.castHom (Nat.pow_dvd_pow p hkm) (ZMod (p ^ k)) (A i j) :=
  rfl

/-- Reflexivity of `zmodMatrixTransHom` at equal levels (`\label{prop:clc-matrix-tower}`). -/
@[simp]
theorem zmodMatrixTransHom_refl (p n m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) :
    zmodMatrixTransHom p n m m le_rfl A = A := by
  ext i j
  rw [zmodMatrixTransHom_apply, ZMod.castHom_self, RingHom.id_apply]

/-- Transitivity of `zmodMatrixTransHom` across $l \le k \le m$
(`\label{prop:clc-matrix-tower}`). -/
theorem zmodMatrixTransHom_trans (p n l k m : ℕ) (hlk : l ≤ k) (hkm : k ≤ m)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) :
    zmodMatrixTransHom p n l k hlk (zmodMatrixTransHom p n k m hkm A) =
      zmodMatrixTransHom p n l m (hlk.trans hkm) A := by
  have hcast :
      (ZMod.castHom (Nat.pow_dvd_pow p hlk) (ZMod (p ^ l))).comp
        (ZMod.castHom (Nat.pow_dvd_pow p hkm) (ZMod (p ^ k))) =
      ZMod.castHom (Nat.pow_dvd_pow p (hlk.trans hkm)) (ZMod (p ^ l)) :=
    Subsingleton.elim _ _
  ext i j
  rw [zmodMatrixTransHom_apply, zmodMatrixTransHom_apply, zmodMatrixTransHom_apply]
  exact RingHom.congr_fun hcast (A i j)

/-- Compatibility of `zmodMatrixTransHom` with `padicMatrixLevelHom` for $k \le m$
(`\label{prop:clc-matrix-tower}`). -/
theorem zmodMatrixTransHom_comp_padicMatrixLevelHom (p n k m : ℕ) [Fact p.Prime]
    (hkm : k ≤ m) :
    (zmodMatrixTransHom p n k m hkm).comp (padicMatrixLevelHom p n m) =
      padicMatrixLevelHom p n k := by
  ext A i j
  rw [RingHom.comp_apply, zmodMatrixTransHom_apply, padicMatrixLevelHom_apply,
    padicMatrixLevelHom_apply]
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow k m hkm) (A i j)

private theorem nat_lt_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ m : ℕ, m < p ^ m
  | 0 => by simp
  | m + 1 => by
      have hih : m < p ^ m := nat_lt_pow_of_two_le hp m
      have hpos : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      have hmul : 2 * p ^ m ≤ p ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right (p ^ m) hp
      omega

/-- Hausdorff separation of $\mathbb{Z}_p$ by its finite congruence quotients
$\mathbb{Z}/p^m\mathbb{Z}$ (`\label{thm:clc-gl-tower}`). -/
theorem padicInt_eq_of_forall_toZModPow_eq (p : ℕ) [hp : Fact p.Prime] {x y : ℤ_[p]}
    (hxy : ∀ m : ℕ, PadicInt.toZModPow m x = PadicInt.toZModPow m y) :
    x = y := by
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_ne
  obtain ⟨m, hm_nat⟩ := exists_nat_gt ‖x - y‖⁻¹
  have hm_pow_nat : m < p ^ m := nat_lt_pow_of_two_le hp.out.two_le m
  have hm_pow_real : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hm_pow_nat
  have hm : ‖x - y‖⁻¹ < (p : ℝ) ^ m := hm_nat.trans hm_pow_real
  have hker : x - y ∈ RingHom.ker (PadicInt.toZModPow m) := by
    rw [RingHom.mem_ker, map_sub, hxy m, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨q, hq⟩ := hker
  have hnorm_le : ‖x - y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [hq, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) (-(m : ℤ)))
      (PadicInt.norm_le_one q)
  have hinv_lt : (p : ℝ) ^ (-(m : ℤ)) < ‖x - y‖ := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_of_inv_lt₀ hnorm_pos hm
  linarith

/-- Hausdorff separation of $M_n(\mathbb{Z}_p)$ across the congruence tower
(`\label{thm:clc-gl-tower}`). -/
theorem padicMatrix_eq_of_forall_levelHom_eq (p n : ℕ) [Fact p.Prime]
    {X Y : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hXY : ∀ m : ℕ, padicMatrixLevelHom p n m X = padicMatrixLevelHom p n m Y) :
    X = Y := by
  refine Matrix.ext fun i j ↦ padicInt_eq_of_forall_toZModPow_eq p fun m ↦ ?_
  exact congrFun (congrFun (hXY m) i) j

/-- Level-$m$ congruence group homomorphism
$\mathrm{GL}_n(\mathbb{Z}_p) \to \mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z})$
(`\label{def:clc-gl-tower}`). -/
@[expose] def padicGlLevelHom (p n m : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[p] →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m)) :=
  Matrix.GeneralLinearGroup.map (PadicInt.toZModPow m)

/-- Underlying matrix of `padicGlLevelHom p n m g` (`\label{def:clc-gl-tower}`). -/
@[simp]
theorem padicGlLevelHom_val (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    (padicGlLevelHom p n m g).val = padicMatrixLevelHom p n m g.val := by
  ext i j
  rfl

/-- Transition homomorphism $\mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z}) \to
\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ for $k \le m$ (`\label{def:clc-gl-tower}`). -/
@[expose] def zmodGlTransHom (p n k m : ℕ) (hkm : k ≤ m) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m)) →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (Nat.pow_dvd_pow p hkm) (ZMod (p ^ k)))

/-- Underlying matrix of `zmodGlTransHom p n k m hkm g` (`\label{def:clc-gl-tower}`). -/
@[simp]
theorem zmodGlTransHom_val (p n k m : ℕ) (hkm : k ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m))) :
    (zmodGlTransHom p n k m hkm g).val = zmodMatrixTransHom p n k m hkm g.val := by
  ext i j
  rfl

/-- Reflexivity of `zmodGlTransHom` (`\label{thm:clc-gl-tower}`). -/
@[simp]
theorem zmodGlTransHom_refl (p n m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m))) :
    zmodGlTransHom p n m m le_rfl g = g :=
  Units.ext (zmodMatrixTransHom_refl p n m g.val)

/-- Transitivity of `zmodGlTransHom` across $l \le k \le m$ (`\label{thm:clc-gl-tower}`). -/
theorem zmodGlTransHom_trans (p n l k m : ℕ) (hlk : l ≤ k) (hkm : k ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m))) :
    zmodGlTransHom p n l k hlk (zmodGlTransHom p n k m hkm g) =
      zmodGlTransHom p n l m (hlk.trans hkm) g :=
  Units.ext (zmodMatrixTransHom_trans p n l k m hlk hkm g.val)

/-- Projective compatibility `zmodGlTransHom p n k m hkm ∘* padicGlLevelHom p n m =
padicGlLevelHom p n k` (`\label{thm:clc-gl-tower}`). -/
theorem zmodGlTransHom_comp_padicGlLevelHom (p n k m : ℕ) [Fact p.Prime] (hkm : k ≤ m) :
    (zmodGlTransHom p n k m hkm).comp (padicGlLevelHom p n m) = padicGlLevelHom p n k := by
  ext g i j
  have hmat := RingHom.congr_fun (zmodMatrixTransHom_comp_padicMatrixLevelHom p n k m hkm) g.val
  exact congrFun (congrFun hmat i) j

/-- Unconstrained projective thread in $\prod_{m \ge 0} \mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z})$
underlying Wagoner's continuous $p$-adic $K$-theory tower (`\label{def:clc-gl-tower}`). -/
structure PadicGlThread (p n : ℕ) where
  /-- Congruence-level component in $\mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z})$. -/
  level : ∀ m : ℕ, Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ m))

/-- Extensionality for `PadicGlThread` (`\label{def:clc-gl-tower}`). -/
@[ext]
theorem PadicGlThread.ext {p n : ℕ} {s t : PadicGlThread p n}
    (h : ∀ m : ℕ, s.level m = t.level m) : s = t := by
  cases s
  cases t
  congr
  exact funext h

/-- Componentwise group structure on `PadicGlThread p n` (`\label{def:clc-gl-tower}`). -/
instance instGroupPadicGlThread (p n : ℕ) : Group (PadicGlThread p n) where
  one := ⟨fun _ ↦ 1⟩
  mul s t := ⟨fun m ↦ s.level m * t.level m⟩
  inv s := ⟨fun m ↦ (s.level m)⁻¹⟩
  div s t := ⟨fun m ↦ s.level m / t.level m⟩
  npow k s := ⟨fun m ↦ (s.level m) ^ k⟩
  zpow k s := ⟨fun m ↦ (s.level m) ^ k⟩
  mul_assoc a b c := PadicGlThread.ext fun m ↦ mul_assoc (a.level m) (b.level m) (c.level m)
  one_mul a := PadicGlThread.ext fun m ↦ one_mul (a.level m)
  mul_one a := PadicGlThread.ext fun m ↦ mul_one (a.level m)
  inv_mul_cancel a := PadicGlThread.ext fun m ↦ inv_mul_cancel (a.level m)
  div_eq_mul_inv a b := PadicGlThread.ext fun m ↦ div_eq_mul_inv (a.level m) (b.level m)
  npow_zero a := PadicGlThread.ext fun m ↦ pow_zero (a.level m)
  npow_succ k a := PadicGlThread.ext fun m ↦ pow_succ (a.level m) k
  zpow_zero' a := PadicGlThread.ext fun m ↦ zpow_zero (a.level m)
  zpow_succ' k a := PadicGlThread.ext fun m ↦ DivInvMonoid.zpow_succ' k (a.level m)
  zpow_neg' k a := PadicGlThread.ext fun m ↦ DivInvMonoid.zpow_neg' k (a.level m)

/-- Levelwise identity component of `PadicGlThread` (`\label{def:clc-gl-tower}`). -/
@[simp] theorem level_one_thread (p n m : ℕ) : (1 : PadicGlThread p n).level m = 1 := rfl

/-- Levelwise product component of `PadicGlThread` (`\label{def:clc-gl-tower}`). -/
@[simp] theorem level_mul_thread (p n m : ℕ) (s t : PadicGlThread p n) :
    (s * t).level m = s.level m * t.level m := rfl

/-- Levelwise inverse component of `PadicGlThread` (`\label{def:clc-gl-tower}`). -/
@[simp] theorem level_inv_thread (p n m : ℕ) (s : PadicGlThread p n) :
    (s⁻¹).level m = (s.level m)⁻¹ := rfl

/-- Canonical projective-tower homomorphism
$\mathrm{GL}_n(\mathbb{Z}_p) \to \prod_{m \ge 0} \mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z})$
(`\label{def:clc-gl-tower}`). -/
@[expose] def padicGlToThread (p n : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[p] →* PadicGlThread p n where
  toFun g := ⟨fun m ↦ padicGlLevelHom p n m g⟩
  map_one' := PadicGlThread.ext fun m ↦ map_one (padicGlLevelHom p n m)
  map_mul' g h := PadicGlThread.ext fun m ↦ map_mul (padicGlLevelHom p n m) g h

/-- Level-$m$ projection of `padicGlToThread` (`\label{def:clc-gl-tower}`). -/
@[simp] theorem padicGlToThread_level (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    (padicGlToThread p n g).level m = padicGlLevelHom p n m g := rfl

/-- Projective transition coherence predicate on `PadicGlThread p n`
(`\label{def:clc-gl-tower}`). -/
def IsCoherentGlThread (p n : ℕ) (t : PadicGlThread p n) : Prop :=
  ∀ (k m : ℕ) (hkm : k ≤ m), zmodGlTransHom p n k m hkm (t.level m) = t.level k

/-- Every element in the image of `padicGlToThread` satisfies `IsCoherentGlThread`
(`\label{thm:clc-gl-tower}`). -/
theorem isCoherentGlThread_padicGlToThread (p n : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    IsCoherentGlThread p n (padicGlToThread p n g) := by
  intro k m hkm
  rw [padicGlToThread_level, padicGlToThread_level]
  exact DFunLike.congr_fun (zmodGlTransHom_comp_padicGlLevelHom p n k m hkm) g

/-- Subgroup of transition-coherent threads inside `PadicGlThread p n`
(`\label{def:clc-gl-tower}`). -/
def coherentGlThreadSubgroup (p n : ℕ) : Subgroup (PadicGlThread p n) where
  carrier := {t | IsCoherentGlThread p n t}
  one_mem' _ _ _ := map_one _
  mul_mem' {a b} ha hb k m hkm := by
    rw [level_mul_thread, map_mul, ha k m hkm, hb k m hkm, level_mul_thread]
  inv_mem' {a} ha k m hkm := by
    rw [level_inv_thread, map_inv, ha k m hkm, level_inv_thread]

/-- Injectivity of the projective congruence tower embedding `padicGlToThread`
(`\label{thm:clc-gl-tower}`). -/
theorem padicGlToThread_injective (p n : ℕ) [Fact p.Prime] :
    Function.Injective (padicGlToThread p n) := by
  intro g h hgh
  refine Units.ext (padicMatrix_eq_of_forall_levelHom_eq p n fun m ↦ ?_)
  have hm : (padicGlToThread p n g).level m = (padicGlToThread p n h).level m :=
    congrArg (fun t ↦ t.level m) hgh
  rw [padicGlToThread_level, padicGlToThread_level] at hm
  exact congrArg Units.val hm

/-! ### 2. Principal Congruence Kernel $I + p^m M_n(\mathbb{Z}_p)$ Filtration -/

/-- Level-$m$ principal congruence kernel
$\Gamma_n(\mathbb{Z}_p, p^m) = \ker\bigl(\mathrm{GL}_n(\mathbb{Z}_p) \to
\mathrm{GL}_n(\mathbb{Z}/p^m\mathbb{Z})\bigr)$ (`\label{def:clc-congruence-kernel}`). -/
@[expose] def padicCongruenceKernel (p n m : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :=
  (padicGlLevelHom p n m).ker

/-- Normality of `padicCongruenceKernel p n m` in $\mathrm{GL}_n(\mathbb{Z}_p)$
(`\label{def:clc-congruence-kernel}`). -/
instance instNormalPadicCongruenceKernel (p n m : ℕ) [Fact p.Prime] :
    (padicCongruenceKernel p n m).Normal :=
  MonoidHom.normal_ker (padicGlLevelHom p n m)

/-- Matrix-level criterion for membership in `padicCongruenceKernel`
(`\label{prop:clc-congruence-kernel}`). -/
theorem mem_padicCongruenceKernel_iff (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    g ∈ padicCongruenceKernel p n m ↔ padicMatrixLevelHom p n m g.val = 1 := by
  unfold padicCongruenceKernel
  rw [MonoidHom.mem_ker, Units.ext_iff, padicGlLevelHom_val]
  rfl

/-- Entrywise $p^m$-divisibility characterization of `padicCongruenceKernel p n m`
(`\label{prop:clc-congruence-kernel}`). -/
theorem mem_padicCongruenceKernel_iff_entry_dvd (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    g ∈ padicCongruenceKernel p n m ↔
      ∀ i j : Fin n,
        ((p : ℤ_[p]) ^ m) ∣ (g.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j) := by
  rw [mem_padicCongruenceKernel_iff]
  constructor
  · intro hg i j
    have hij : PadicInt.toZModPow m (g.val i j) =
        PadicInt.toZModPow m ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j) := by
      have h1 : padicMatrixLevelHom p n m 1 = 1 := map_one (padicMatrixLevelHom p n m)
      rw [← h1] at hg
      exact congrFun (congrFun hg i) j
    have hker : g.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j ∈
        RingHom.ker (PadicInt.toZModPow m) := by
      rw [RingHom.mem_ker, map_sub, hij, sub_self]
    rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  · intro hdvd
    ext i j
    have hker : g.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j ∈
        RingHom.ker (PadicInt.toZModPow m) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hdvd i j
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
    have h1 : padicMatrixLevelHom p n m 1 = 1 := map_one (padicMatrixLevelHom p n m)
    rw [padicMatrixLevelHom_apply, hker, ← padicMatrixLevelHom_apply, h1]

/-- At level $m = 0$, `padicCongruenceKernel p n 0` is the full group $\top$
(`\label{prop:clc-congruence-kernel}`). -/
@[simp]
theorem padicCongruenceKernel_zero_eq_top (p n : ℕ) [Fact p.Prime] :
    padicCongruenceKernel p n 0 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_padicCongruenceKernel_iff_entry_dvd]
  intro i j
  rw [pow_zero]
  exact one_dvd _

/-- Antitone filtration `k ≤ m → padicCongruenceKernel p n m ≤ padicCongruenceKernel p n k`
(`\label{prop:clc-congruence-kernel}`). -/
theorem padicCongruenceKernel_antitone (p n : ℕ) [Fact p.Prime] {k m : ℕ} (hkm : k ≤ m) :
    padicCongruenceKernel p n m ≤ padicCongruenceKernel p n k := by
  intro g hg
  rw [padicCongruenceKernel, MonoidHom.mem_ker, ← zmodGlTransHom_comp_padicGlLevelHom p n k m hkm,
    MonoidHom.comp_apply]
  have hgm : padicGlLevelHom p n m g = 1 := hg
  rw [hgm, map_one]

/-- Hausdorff trivial intersection $\bigcap_{m \ge 0} \Gamma_n(\mathbb{Z}_p, p^m) = \{1\}$
(`\label{prop:clc-congruence-kernel}`). -/
theorem iInf_padicCongruenceKernel_eq_bot (p n : ℕ) [Fact p.Prime] :
    (⨅ m : ℕ, padicCongruenceKernel p n m) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_bot]
  refine padicGlToThread_injective p n ?_
  ext m i j
  have hgm : padicGlLevelHom p n m g = 1 := hg m
  rw [padicGlToThread_level, hgm, map_one, level_one_thread]

/-- Any $p$-adic integer with non-zero residue in $\mathbb{Z}/p\mathbb{Z}$ is a unit in
$\mathbb{Z}_p$ (`\label{thm:clc-principal-unit}`). -/
theorem isUnit_padicInt_of_toZMod_ne_zero (p : ℕ) [Fact p.Prime] {z : ℤ_[p]}
    (hz : PadicInt.toZMod z ≠ 0) :
    IsUnit z := by
  by_contra hnot
  have hnon : z ∈ nonunits ℤ_[p] := mem_nonunits_iff.mpr hnot
  have hmax : z ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal z).mpr hnon
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmax
  exact hz hmax

private theorem toZMod_padicPow_eq_zero (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    PadicInt.toZMod ((p : ℤ_[p]) ^ m) = 0 := by
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  rw [map_pow, hp0, zero_pow (by omega)]

private theorem toZMod_mapMatrix_one_add_pow_smul (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    PadicInt.toZMod.mapMatrix (1 + ((p : ℤ_[p]) ^ m) • X) =
      (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  ext i j
  change PadicInt.toZMod ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j + ((p : ℤ_[p]) ^ m) * X i j) =
    (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j
  rw [map_add, map_mul, toZMod_padicPow_eq_zero p m hm, zero_mul, add_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- For every $m \ge 1$ and $X \in M_n(\mathbb{Z}_p)$, the matrix $I + p^m X$ is invertible in
$M_n(\mathbb{Z}_p)$ (`\label{thm:clc-principal-unit}`). -/
theorem isUnit_one_add_padicPow_smul_matrix (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    IsUnit (1 + ((p : ℤ_[p]) ^ m) • X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_padicInt_of_toZMod_ne_zero p ?_
  rw [PadicInt.toZMod.map_det, toZMod_mapMatrix_one_add_pow_smul p n m hm X, Matrix.det_one]
  exact one_ne_zero

/-- Constructive principal congruence element $I + p^m X \in \mathrm{GL}_n(\mathbb{Z}_p)$ for
$m \ge 1$ and $X \in M_n(\mathbb{Z}_p)$ (`\label{def:clc-congruence-kernel}`). -/
@[expose] def principalCongruenceUnit (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[p] :=
  (isUnit_one_add_padicPow_smul_matrix p n m hm X).unit

/-- Underlying matrix of `principalCongruenceUnit p n m hm X`
(`\label{thm:clc-principal-unit}`). -/
@[simp] theorem principalCongruenceUnit_val (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    (principalCongruenceUnit p n m hm X).val = 1 + ((p : ℤ_[p]) ^ m) • X := rfl

/-- Zero matrix maps to `1` under `principalCongruenceUnit` (`\label{thm:clc-principal-unit}`). -/
@[simp] theorem principalCongruenceUnit_zero (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    principalCongruenceUnit p n m hm 0 = 1 := by
  ext i j
  simp

/-- Every `principalCongruenceUnit p n m hm X` lies in `padicCongruenceKernel p n m`
(`\label{thm:clc-principal-unit}`). -/
theorem principalCongruenceUnit_mem_kernel (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    principalCongruenceUnit p n m hm X ∈ padicCongruenceKernel p n m := by
  rw [mem_padicCongruenceKernel_iff_entry_dvd]
  intro i j
  rw [principalCongruenceUnit_val]
  refine ⟨X i j, ?_⟩
  change ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j + ((p : ℤ_[p]) ^ m) * X i j) -
    (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j = ((p : ℤ_[p]) ^ m) * X i j
  ring

private theorem padicPow_ne_zero (p m : ℕ) [hp : Fact p.Prime] :
    ((p : ℤ_[p]) ^ m) ≠ 0 :=
  pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- Injectivity of `principalCongruenceUnit p n m hm` on $M_n(\mathbb{Z}_p)$
(`\label{thm:clc-principal-unit}`). -/
theorem principalCongruenceUnit_injective (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Function.Injective (principalCongruenceUnit p n m hm) := by
  intro X Y hXY
  have hsmul : ((p : ℤ_[p]) ^ m) • X = ((p : ℤ_[p]) ^ m) • Y :=
    add_left_cancel (congrArg Units.val hXY)
  refine Matrix.ext fun i j ↦ ?_
  exact mul_left_cancel₀ (padicPow_ne_zero p m) (congrFun (congrFun hsmul i) j)

/-- Unique matrix perturbation $X \in M_n(\mathbb{Z}_p)$ satisfying $g = I + p^m X$ for
$g \in \Gamma_n(\mathbb{Z}_p, p^m)$ (`\label{def:clc-congruence-kernel}`). -/
def padicPerturbationMatrix (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    Matrix (Fin n) (Fin n) ℤ_[p] :=
  fun i j ↦
    @dite _ (g ∈ padicCongruenceKernel p n m) (Classical.propDecidable _)
      (fun hg ↦ Classical.choose ((mem_padicCongruenceKernel_iff_entry_dvd p n m g).mp hg i j))
      (fun _ ↦ 0)

/-- Reconstruction identity $I + p^m \cdot \mathrm{padicPerturbationMatrix}(g) = g$ for
$g \in \Gamma_n(\mathbb{Z}_p, p^m)$ (`\label{thm:clc-principal-unit}`). -/
theorem one_add_pow_smul_padicPerturbationMatrix (p n m : ℕ) [Fact p.Prime]
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]}
    (hg : g ∈ padicCongruenceKernel p n m) :
    1 + ((p : ℤ_[p]) ^ m) • padicPerturbationMatrix p n m g = g.val := by
  refine Matrix.ext fun i j ↦ ?_
  have hpert : padicPerturbationMatrix p n m g i j =
      Classical.choose ((mem_padicCongruenceKernel_iff_entry_dvd p n m g).mp hg i j) := by
    unfold padicPerturbationMatrix
    split_ifs
    rfl
  have hspec :=
    Classical.choose_spec ((mem_padicCongruenceKernel_iff_entry_dvd p n m g).mp hg i j)
  change (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j +
      ((p : ℤ_[p]) ^ m) * padicPerturbationMatrix p n m g i j = g.val i j
  rw [hpert, ← hspec]
  ring

/-- Right-inverse identity `principalCongruenceUnit ∘ padicPerturbationMatrix = id` on
`padicCongruenceKernel p n m` for $m \ge 1$ (`\label{thm:clc-principal-unit}`). -/
theorem principalCongruenceUnit_padicPerturbationMatrix (p n m : ℕ) [Fact p.Prime]
    (hm : 1 ≤ m) {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]}
    (hg : g ∈ padicCongruenceKernel p n m) :
    principalCongruenceUnit p n m hm (padicPerturbationMatrix p n m g) = g :=
  Units.ext (one_add_pow_smul_padicPerturbationMatrix p n m hg)

/-- Left-inverse identity `padicPerturbationMatrix (principalCongruenceUnit X) = X` for $m \ge 1$
(`\label{thm:clc-principal-unit}`). -/
@[simp]
theorem padicPerturbationMatrix_principalCongruenceUnit (p n m : ℕ) [Fact p.Prime]
    (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicPerturbationMatrix p n m (principalCongruenceUnit p n m hm X) = X := by
  refine principalCongruenceUnit_injective p n m hm ?_
  exact principalCongruenceUnit_padicPerturbationMatrix p n m hm
    (principalCongruenceUnit_mem_kernel p n m hm X)

/-! ### 3. Graded Congruence Quotients $M_n(\mathbb{F}_p)$ and Lazard Commutator Law -/

/-- Associator Lie bracket $[X, Y] = X Y - Y X$ on $n \times n$ matrices over a ring $R$
(`\label{def:clc-graded-quotient}`). -/
@[expose] def matrixLieBracket {R : Type*} [Ring R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  X * Y - Y * X

/-- Definitional expansion of `matrixLieBracket` (`\label{prop:clc-lie-identities}`). -/
theorem matrixLieBracket_def {R : Type*} [Ring R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixLieBracket X Y = X * Y - Y * X :=
  rfl

/-- Self-bracket vanishing $[X, X] = 0$ (`\label{prop:clc-lie-identities}`). -/
@[simp]
theorem matrixLieBracket_self {R : Type*} [Ring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    matrixLieBracket X X = 0 :=
  sub_self (X * X)

/-- Skew-symmetry $[Y, X] = -[X, Y]$ (`\label{prop:clc-lie-identities}`). -/
theorem matrixLieBracket_swap {R : Type*} [Ring R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixLieBracket Y X = -matrixLieBracket X Y := by
  rw [matrixLieBracket_def, matrixLieBracket_def, neg_sub]

/-- Jacobi identity $[[X, Y], Z] + [[Y, Z], X] + [[Z, X], Y] = 0$ on $M_n(R)$
(`\label{prop:clc-lie-identities}`). -/
theorem matrixLieBracket_jacobi {R : Type*} [Ring R] {n : ℕ}
    (X Y Z : Matrix (Fin n) (Fin n) R) :
    matrixLieBracket (matrixLieBracket X Y) Z +
      matrixLieBracket (matrixLieBracket Y Z) X +
      matrixLieBracket (matrixLieBracket Z X) Y = 0 := by
  simp only [matrixLieBracket_def, sub_mul, mul_sub, mul_assoc]
  abel

private theorem one_add_smul_mul_one_add_smul {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (X Y : Matrix (Fin n) (Fin n) R) :
    (1 + a • X) * (1 + b • Y) = 1 + a • X + b • Y + (a * b) • (X * Y) := by
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  abel

private theorem perturbation_mul_eq (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    {g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]}
    (hg : g ∈ padicCongruenceKernel p n m) (hh : h ∈ padicCongruenceKernel p n m) :
    padicPerturbationMatrix p n m (g * h) =
      padicPerturbationMatrix p n m g + padicPerturbationMatrix p n m h +
        ((p : ℤ_[p]) ^ m) •
          (padicPerturbationMatrix p n m g * padicPerturbationMatrix p n m h) := by
  let X := padicPerturbationMatrix p n m g
  let Y := padicPerturbationMatrix p n m h
  have hg_val : g.val = 1 + ((p : ℤ_[p]) ^ m) • X :=
    (one_add_pow_smul_padicPerturbationMatrix p n m hg).symm
  have hh_val : h.val = 1 + ((p : ℤ_[p]) ^ m) • Y :=
    (one_add_pow_smul_padicPerturbationMatrix p n m hh).symm
  have hprod : g * h =
      principalCongruenceUnit p n m hm (X + Y + ((p : ℤ_[p]) ^ m) • (X * Y)) := by
    apply Units.ext
    rw [Units.val_mul, hg_val, hh_val, principalCongruenceUnit_val,
      one_add_smul_mul_one_add_smul, smul_add, smul_add, smul_smul]
    abel
  rw [hprod, padicPerturbationMatrix_principalCongruenceUnit]

/-- Wagoner's graded congruence homomorphism
$\Gamma_n(\mathbb{Z}_p, p^m) \to M_n(\mathbb{F}_p)$ sending $I + p^m X \mapsto (X \bmod p)$ for
$m \ge 1$ (`\label{def:clc-graded-quotient}`). -/
@[expose] def gradedCongruenceHom (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    padicCongruenceKernel p n m →* Multiplicative (Matrix (Fin n) (Fin n) (ZMod p)) where
  toFun g := Multiplicative.ofAdd (PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m g.1))
  map_one' := by
    have h1 : (1 : padicCongruenceKernel p n m).1 = principalCongruenceUnit p n m hm 0 :=
      (principalCongruenceUnit_zero p n m hm).symm
    rw [h1, padicPerturbationMatrix_principalCongruenceUnit, map_zero]
    rfl
  map_mul' g h := by
    have hmul := perturbation_mul_eq p n m hm g.2 h.2
    change Multiplicative.ofAdd
        (PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m (g.1 * h.1))) =
      Multiplicative.ofAdd (PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m g.1)) *
        Multiplicative.ofAdd (PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m h.1))
    rw [← ofAdd_add, hmul]
    refine congrArg Multiplicative.ofAdd ?_
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, toZMod_padicPow_eq_zero p m hm, zero_mul, add_zero]

/-- Evaluation of `gradedCongruenceHom` on `principalCongruenceUnit`
(`\label{thm:clc-graded-isomorphism}`). -/
@[simp]
theorem gradedCongruenceHom_principal (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    gradedCongruenceHom p n m hm
        ⟨principalCongruenceUnit p n m hm X, principalCongruenceUnit_mem_kernel p n m hm X⟩ =
      Multiplicative.ofAdd (PadicInt.toZMod.mapMatrix X) := by
  unfold gradedCongruenceHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [padicPerturbationMatrix_principalCongruenceUnit]

/-- Surjectivity of `gradedCongruenceHom p n m hm` onto $M_n(\mathbb{F}_p)$
(`\label{thm:clc-graded-isomorphism}`). -/
theorem gradedCongruenceHom_surjective (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Function.Surjective (gradedCongruenceHom p n m hm) := by
  intro y
  let M : Matrix (Fin n) (Fin n) (ZMod p) := Multiplicative.toAdd y
  let X : Matrix (Fin n) (Fin n) ℤ_[p] := fun i j ↦ ((M i j).val : ℤ_[p])
  refine ⟨⟨principalCongruenceUnit p n m hm X,
    principalCongruenceUnit_mem_kernel p n m hm X⟩, ?_⟩
  rw [gradedCongruenceHom_principal]
  refine Multiplicative.toAdd.injective ?_
  change PadicInt.toZMod.mapMatrix X = M
  ext i j
  change PadicInt.toZMod (((M i j).val : ℕ) : ℤ_[p]) = M i j
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Exact kernel identification
$\ker(\mathrm{gradedCongruenceHom}) = \Gamma_n(\mathbb{Z}_p, p^{m+1})$ inside
$\Gamma_n(\mathbb{Z}_p, p^m)$ (`\label{thm:clc-graded-isomorphism}`). -/
theorem ker_gradedCongruenceHom_eq (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    (gradedCongruenceHom p n m hm).ker =
      (padicCongruenceKernel p n (m + 1)).comap (padicCongruenceKernel p n m).subtype := by
  have hker_p : RingHom.ker PadicInt.toZMod = Ideal.span {(p : ℤ_[p])} :=
    PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_padicCongruenceKernel_iff_entry_dvd]
  have hg_eq : g.1.val = 1 + ((p : ℤ_[p]) ^ m) • padicPerturbationMatrix p n m g.1 :=
    (one_add_pow_smul_padicPerturbationMatrix p n m g.2).symm
  constructor
  · intro hker i j
    have hmat : PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m g.1) = 0 :=
      Multiplicative.ofAdd.injective hker
    have hij : PadicInt.toZMod (padicPerturbationMatrix p n m g.1 i j) = 0 :=
      congrFun (congrFun hmat i) j
    have hdvd_p : (p : ℤ_[p]) ∣ padicPerturbationMatrix p n m g.1 i j := by
      rw [← Ideal.mem_span_singleton, ← hker_p, RingHom.mem_ker]
      exact hij
    obtain ⟨q, hq⟩ := hdvd_p
    refine ⟨q, ?_⟩
    rw [hg_eq]
    change ((1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j +
        ((p : ℤ_[p]) ^ m) * padicPerturbationMatrix p n m g.1 i j) -
      (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j = ((p : ℤ_[p]) ^ (m + 1)) * q
    rw [hq, pow_succ]
    ring
  · intro hdvd
    refine Multiplicative.toAdd.injective ?_
    change PadicInt.toZMod.mapMatrix (padicPerturbationMatrix p n m g.1) = 0
    ext i j
    obtain ⟨q, hq⟩ := hdvd i j
    have hent : ((p : ℤ_[p]) ^ m) * padicPerturbationMatrix p n m g.1 i j =
        ((p : ℤ_[p]) ^ (m + 1)) * q := by
      have hg_ij : g.1.val i j =
          (1 : Matrix (Fin n) (Fin n) ℤ_[p]) i j +
            ((p : ℤ_[p]) ^ m) * padicPerturbationMatrix p n m g.1 i j :=
        congrFun (congrFun hg_eq i) j
      rw [hg_ij, add_sub_cancel_left] at hq
      exact hq
    have hpert : padicPerturbationMatrix p n m g.1 i j = (p : ℤ_[p]) * q := by
      apply mul_left_cancel₀ (padicPow_ne_zero p m)
      rw [hent, pow_succ]
      ring
    have hmem : padicPerturbationMatrix p n m g.1 i j ∈ RingHom.ker PadicInt.toZMod := by
      rw [hker_p, Ideal.mem_span_singleton]
      exact ⟨q, hpert⟩
    exact hmem

/-- Wagoner's canonical additive isomorphism
$\Gamma_n(\mathbb{Z}_p, p^m) / \Gamma_n(\mathbb{Z}_p, p^{m+1}) \xrightarrow{\sim}
M_n(\mathbb{F}_p)$ for $m \ge 1$ (`\label{thm:clc-graded-isomorphism}`). -/
@[expose] def gradedCongruenceQuotAddEquiv (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Additive
      (padicCongruenceKernel p n m ⧸
        (padicCongruenceKernel p n (m + 1)).comap (padicCongruenceKernel p n m).subtype) ≃+
      Matrix (Fin n) (Fin n) (ZMod p) := by
  let N := (padicCongruenceKernel p n (m + 1)).comap (padicCongruenceKernel p n m).subtype
  have hN_eq : N = (gradedCongruenceHom p n m hm).ker :=
    (ker_gradedCongruenceHom_eq p n m hm).symm
  let _ : N.Normal := by
    rw [hN_eq]
    exact MonoidHom.normal_ker _
  let descHom : (padicCongruenceKernel p n m ⧸ N) →*
      Multiplicative (Matrix (Fin n) (Fin n) (ZMod p)) :=
    QuotientGroup.lift N (gradedCongruenceHom p n m hm) fun x hx ↦ by
      rwa [hN_eq] at hx
  have hbij : Function.Bijective (fun q : Additive (padicCongruenceKernel p n m ⧸ N) ↦
      Multiplicative.toAdd (descHom (Additive.toMul q))) := by
    constructor
    · intro a b hab
      have hmul : descHom (Additive.toMul a) = descHom (Additive.toMul b) :=
        Multiplicative.toAdd.injective hab
      obtain ⟨xa, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
      obtain ⟨xb, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
      have hker : xa⁻¹ * xb ∈ (gradedCongruenceHom p n m hm).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        exact hmul
      rw [← hN_eq] at hker
      have hq : (QuotientGroup.mk (s := N) xa) = (QuotientGroup.mk (s := N) xb) :=
        QuotientGroup.eq.mpr hker
      exact Additive.toMul.injective hq
    · intro M
      obtain ⟨x, hx⟩ := gradedCongruenceHom_surjective p n m hm (Multiplicative.ofAdd M)
      refine ⟨Additive.ofMul (QuotientGroup.mk (s := N) x), ?_⟩
      change Multiplicative.toAdd (gradedCongruenceHom p n m hm x) = M
      rw [hx]
      rfl
  exact AddEquiv.ofBijective
    ({ toFun := fun q ↦ Multiplicative.toAdd (descHom (Additive.toMul q))
       map_zero' := by
         change Multiplicative.toAdd (descHom 1) = 0
         rw [map_one]
         rfl
       map_add' := fun a b ↦ by
         change Multiplicative.toAdd (descHom (Additive.toMul a * Additive.toMul b)) = _
         rw [map_mul, toAdd_mul] } :
      Additive (padicCongruenceKernel p n m ⧸ N) →+ Matrix (Fin n) (Fin n) (ZMod p))
    hbij

/-- Exact cardinality $|\Gamma_n(\mathbb{Z}_p, p^m) / \Gamma_n(\mathbb{Z}_p, p^{m+1})| = p^{n^2}$
for $m \ge 1$ (`\label{thm:clc-graded-isomorphism}`). -/
theorem card_gradedCongruenceQuot_eq (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card
        (padicCongruenceKernel p n m ⧸
          (padicCongruenceKernel p n (m + 1)).comap (padicCongruenceKernel p n m).subtype) =
      p ^ (n ^ 2) := by
  let e := (gradedCongruenceQuotAddEquiv p n m hm).toEquiv
  have hcard :
      Nat.card
          (padicCongruenceKernel p n m ⧸
            (padicCongruenceKernel p n (m + 1)).comap (padicCongruenceKernel p n m).subtype) =
        Nat.card (Matrix (Fin n) (Fin n) (ZMod p)) :=
    Nat.card_congr e
  rw [hcard, Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Fin n → ZMod p) = p ^ (n ^ 2)
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
    ← pow_mul, sq]

private theorem commutator_matrix_identity {n : ℕ} (p k m : ℕ) [Fact p.Prime]
    (X Y : Matrix (Fin n) (Fin n) ℤ_[p])
    (g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[p])
    (hg : g.val = 1 + ((p : ℤ_[p]) ^ k) • X)
    (hh : h.val = 1 + ((p : ℤ_[p]) ^ m) • Y) :
    (g * h * g⁻¹ * h⁻¹).val =
      1 + ((p : ℤ_[p]) ^ (k + m)) • ((matrixLieBracket X Y) * (h * g)⁻¹.val) := by
  have hdiff : g.val * h.val - h.val * g.val =
      ((p : ℤ_[p]) ^ (k + m)) • matrixLieBracket X Y := by
    rw [hg, hh, one_add_smul_mul_one_add_smul, one_add_smul_mul_one_add_smul,
      ← pow_add, ← pow_add, add_comm m k, matrixLieBracket_def, smul_sub]
    abel
  have hinv : (h * g).val * (h * g)⁻¹.val = 1 := (h * g).val_inv
  calc (g * h * g⁻¹ * h⁻¹).val
      = (g.val * h.val) * (h * g)⁻¹.val := by
          rw [mul_assoc (g * h) g⁻¹ h⁻¹, ← _root_.mul_inv_rev h g, Units.val_mul, Units.val_mul]
    _ = ((h.val * g.val) + (g.val * h.val - h.val * g.val)) * (h * g)⁻¹.val := by
          rw [add_sub_cancel]
    _ = (h * g).val * (h * g)⁻¹.val +
          (((p : ℤ_[p]) ^ (k + m)) • matrixLieBracket X Y) * (h * g)⁻¹.val := by
          rw [add_mul, hdiff, Units.val_mul]
    _ = 1 + ((p : ℤ_[p]) ^ (k + m)) • ((matrixLieBracket X Y) * (h * g)⁻¹.val) := by
          rw [hinv, Matrix.smul_mul]

/-- **Lazard Congruence Commutator Inclusion**: for $g \in \Gamma_n(\mathbb{Z}_p, p^k)$ and
$h \in \Gamma_n(\mathbb{Z}_p, p^m)$ ($k, m \ge 1$), the group commutator $g h g^{-1} h^{-1}$ lies
in $\Gamma_n(\mathbb{Z}_p, p^{k+m})$ (`\label{thm:clc-lazard-commutator}`). -/
theorem commutator_mem_padicCongruenceKernel_add (p n k m : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hm : 1 ≤ m)
    {g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]}
    (hg : g ∈ padicCongruenceKernel p n k) (hh : h ∈ padicCongruenceKernel p n m) :
    g * h * g⁻¹ * h⁻¹ ∈ padicCongruenceKernel p n (k + m) := by
  have hg_val := (one_add_pow_smul_padicPerturbationMatrix p n k hg).symm
  have hh_val := (one_add_pow_smul_padicPerturbationMatrix p n m hh).symm
  have hcomm_eq : g * h * g⁻¹ * h⁻¹ =
      principalCongruenceUnit p n (k + m) (by omega)
        ((matrixLieBracket (padicPerturbationMatrix p n k g)
          (padicPerturbationMatrix p n m h)) * (h * g)⁻¹.val) :=
    Units.ext (commutator_matrix_identity p k m _ _ g h hg_val hh_val)
  rw [hcomm_eq]
  exact principalCongruenceUnit_mem_kernel p n (k + m) (by omega) _

/-- **Lazard Commutator-to-Lie-Bracket Comparison**: for $X, Y \in M_n(\mathbb{Z}_p)$ and
$k, m \ge 1$, the graded congruence class of $[I + p^k X, I + p^m Y] \in
\Gamma_n(\mathbb{Z}_p, p^{k+m})$ equals the matrix Lie bracket
$[(X \bmod p), (Y \bmod p)] \in M_n(\mathbb{F}_p)$ (`\label{thm:clc-lazard-commutator}`). -/
theorem gradedCongruenceHom_commutator_eq_lieBracket (p n k m : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (hm : 1 ≤ m) (X Y : Matrix (Fin n) (Fin n) ℤ_[p]) :
    let g := principalCongruenceUnit p n k hk X
    let h := principalCongruenceUnit p n m hm Y
    gradedCongruenceHom p n (k + m) (by omega)
        ⟨g * h * g⁻¹ * h⁻¹,
          commutator_mem_padicCongruenceKernel_add p n k m hk hm
            (principalCongruenceUnit_mem_kernel p n k hk X)
            (principalCongruenceUnit_mem_kernel p n m hm Y)⟩ =
      Multiplicative.ofAdd
        (matrixLieBracket (PadicInt.toZMod.mapMatrix X) (PadicInt.toZMod.mapMatrix Y)) := by
  intro g h
  have hcomm_unit : g * h * g⁻¹ * h⁻¹ =
      principalCongruenceUnit p n (k + m) (by omega)
        ((matrixLieBracket X Y) * (h * g)⁻¹.val) :=
    Units.ext (commutator_matrix_identity p k m X Y g h rfl rfl)
  have hsub :
      (⟨g * h * g⁻¹ * h⁻¹,
        commutator_mem_padicCongruenceKernel_add p n k m hk hm
          (principalCongruenceUnit_mem_kernel p n k hk X)
          (principalCongruenceUnit_mem_kernel p n m hm Y)⟩ :
          padicCongruenceKernel p n (k + m)) =
      ⟨principalCongruenceUnit p n (k + m) (by omega)
          ((matrixLieBracket X Y) * (h * g)⁻¹.val),
        principalCongruenceUnit_mem_kernel p n (k + m) (by omega) _⟩ :=
    Subtype.ext hcomm_unit
  rw [hsub, gradedCongruenceHom_principal]
  refine congrArg Multiplicative.ofAdd ?_
  have hg1 : PadicInt.toZMod.mapMatrix g.val = 1 := toZMod_mapMatrix_one_add_pow_smul p n k hk X
  have hh1 : PadicInt.toZMod.mapMatrix h.val = 1 := toZMod_mapMatrix_one_add_pow_smul p n m hm Y
  have hinv_mod : PadicInt.toZMod.mapMatrix (h * g)⁻¹.val = 1 := by
    have hmap := congrArg PadicInt.toZMod.mapMatrix (h * g).val_inv
    rw [map_mul, Units.val_mul, map_mul, hh1, hg1, one_mul, one_mul, map_one] at hmap
    exact hmap
  rw [map_mul, hinv_mod, mul_one, matrixLieBracket_def, map_sub, map_mul, map_mul,
    matrixLieBracket_def]

/-! ### 4. Lazard Lie Comparison Cocycles and $p$-adic Determinant Linearization -/

/-- Continuous-to-analytic matrix Lie cochain of degree `d` and filtration weight `scale` on
$\mathfrak{gl}_n(\mathbb{Z}_p) = M_n(\mathbb{Z}_p)$ (`\label{def:clc-lazard-cochain}`). -/
structure LazardLieCochain (p n d : ℕ) [Fact p.Prime] where
  /-- Congruence filtration scale parameter. -/
  scale : ℕ
  /-- Underlying $p$-adic multilinear evaluation on $d$-tuples of $n \times n$ matrices. -/
  eval : (Fin d → Matrix (Fin n) (Fin n) ℤ_[p]) → ℤ_[p]

/-- Adjoint $\mathrm{GL}_n(\mathbb{Z}_p)$-conjugation invariance predicate on `LazardLieCochain`
(`\label{def:clc-lazard-cochain}`). -/
def IsGlConjugationInvariant (p n d : ℕ) [Fact p.Prime] (C : LazardLieCochain p n d) : Prop :=
  ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p])
    (Xs : Fin d → Matrix (Fin n) (Fin n) ℤ_[p]),
    C.eval (fun r ↦ g.val * Xs r * g.inv) = C.eval Xs

/-- Alternating vanishing predicate asserting `C.eval Xs = 0` whenever two distinct slots coincide
(`\label{def:clc-lazard-cochain}`). -/
def IsAlternatingPairZero (p n d : ℕ) [Fact p.Prime] (C : LazardLieCochain p n d) : Prop :=
  ∀ (Xs : Fin d → Matrix (Fin n) (Fin n) ℤ_[p]) (a b : Fin d),
    a ≠ b → Xs a = Xs b → C.eval Xs = 0

/-- Identical vanishing of the matrix trace on Lie brackets $\mathrm{tr}([X, Y]) = 0$
(`\label{prop:clc-lie-identities}`). -/
@[simp]
theorem trace_matrixLieBracket_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) :
    (matrixLieBracket X Y).trace = 0 := by
  rw [matrixLieBracket_def, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- Conjugation invariance $\mathrm{tr}(g X g^{-1}) = \mathrm{tr}(X)$ under any $g \in
\mathrm{GL}_n(R)$ (`\label{prop:clc-lie-identities}`). -/
theorem trace_conj_gl_eq {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    (g.val * X * g.inv).trace = X.trace := by
  rw [Matrix.trace_mul_comm (g.val * X) g.inv, ← mul_assoc, g.inv_val, one_mul]

/-- Adjoint invariance of the trace pairing:
$\mathrm{tr}([A, B] C) + \mathrm{tr}(B [A, C]) = 0$ (`\label{prop:clc-lie-identities}`). -/
theorem trace_mul_lieBracket_invariant {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) :
    ((matrixLieBracket A B) * C).trace + (B * (matrixLieBracket A C)).trace = 0 := by
  rw [matrixLieBracket_def, matrixLieBracket_def, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, mul_assoc, mul_assoc, Matrix.trace_mul_comm A (B * C),
    ← mul_assoc B C A, Matrix.trace_mul_comm (B * C) A]
  abel

private theorem trace_lieBracket_mul_eq_mul_lieBracket {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) :
    ((matrixLieBracket A B) * C).trace = (A * (matrixLieBracket B C)).trace := by
  have h := trace_mul_lieBracket_invariant B A C
  have hsw : matrixLieBracket B A = -matrixLieBracket A B := matrixLieBracket_swap A B
  rw [hsw, neg_mul, Matrix.trace_neg] at h
  exact neg_add_eq_zero.mp h

/-- Degree-$1$ Lazard continuous trace cochain $X_0 \mapsto \mathrm{tr}(X_0)$ on
$\mathfrak{gl}_n(\mathbb{Z}_p)$ (`\label{def:clc-lazard-cochain}`). -/
@[expose] def lazardTraceOne (p n : ℕ) [Fact p.Prime] : LazardLieCochain p n 1 where
  scale := 1
  eval Xs := (Xs 0).trace

/-- Pointwise evaluation of `lazardTraceOne` (`\label{def:clc-lazard-cochain}`). -/
@[simp] theorem lazardTraceOne_eval (p n : ℕ) [Fact p.Prime]
    (Xs : Fin 1 → Matrix (Fin n) (Fin n) ℤ_[p]) :
    (lazardTraceOne p n).eval Xs = (Xs 0).trace := rfl

/-- Conjugation invariance and Chevalley–Eilenberg $1$-cocycle closedness of `lazardTraceOne`
(`\label{thm:clc-cartan-cocycle}`). -/
theorem lazardTraceOne_invariant_and_closed (p n : ℕ) [Fact p.Prime] :
    IsGlConjugationInvariant p n 1 (lazardTraceOne p n) ∧
      ∀ X Y : Matrix (Fin n) (Fin n) ℤ_[p],
        (lazardTraceOne p n).eval (fun _ ↦ matrixLieBracket X Y) = 0 :=
  ⟨fun g Xs ↦ trace_conj_gl_eq g (Xs 0), fun X Y ↦ trace_matrixLieBracket_eq_zero X Y⟩

/-- Degree-$3$ Lazard–Cartan cyclic Lie cochain
$(X_0, X_1, X_2) \mapsto \mathrm{tr}([X_0, X_1] X_2)$ on $\mathfrak{gl}_n(\mathbb{Z}_p)$
(`\label{def:clc-lazard-cochain}`). -/
@[expose] def lazardCartanThree (p n : ℕ) [Fact p.Prime] : LazardLieCochain p n 3 where
  scale := 3
  eval Xs := ((matrixLieBracket (Xs 0) (Xs 1)) * Xs 2).trace

/-- Pointwise evaluation of `lazardCartanThree` (`\label{def:clc-lazard-cochain}`). -/
@[simp] theorem lazardCartanThree_eval (p n : ℕ) [Fact p.Prime]
    (Xs : Fin 3 → Matrix (Fin n) (Fin n) ℤ_[p]) :
    (lazardCartanThree p n).eval Xs = ((matrixLieBracket (Xs 0) (Xs 1)) * Xs 2).trace := rfl

/-- $\mathrm{GL}_n(\mathbb{Z}_p)$-conjugation invariance and pairwise alternating vanishing of
`lazardCartanThree` (`\label{thm:clc-cartan-cocycle}`). -/
theorem lazardCartanThree_invariant_and_alternating (p n : ℕ) [Fact p.Prime] :
    IsGlConjugationInvariant p n 3 (lazardCartanThree p n) ∧
      IsAlternatingPairZero p n 3 (lazardCartanThree p n) := by
  constructor
  · intro g Xs
    change ((matrixLieBracket (g.val * Xs 0 * g.inv) (g.val * Xs 1 * g.inv)) *
        (g.val * Xs 2 * g.inv)).trace = ((matrixLieBracket (Xs 0) (Xs 1)) * Xs 2).trace
    have hconj_mul : ∀ A B : Matrix (Fin n) (Fin n) ℤ_[p],
        (g.val * A * g.inv) * (g.val * B * g.inv) = g.val * (A * B) * g.inv := fun A B ↦ by
      calc (g.val * A * g.inv) * (g.val * B * g.inv)
          = g.val * A * (g.inv * g.val) * B * g.inv := by simp only [mul_assoc]
        _ = g.val * (A * B) * g.inv := by rw [g.inv_val, mul_one, mul_assoc g.val A B]
    have hbr : matrixLieBracket (g.val * Xs 0 * g.inv) (g.val * Xs 1 * g.inv) =
        g.val * matrixLieBracket (Xs 0) (Xs 1) * g.inv := by
      rw [matrixLieBracket_def, matrixLieBracket_def, hconj_mul, hconj_mul, mul_sub, sub_mul]
    rw [hbr, hconj_mul, trace_conj_gl_eq]
  · intro Xs a b hne heq
    change ((matrixLieBracket (Xs 0) (Xs 1)) * Xs 2).trace = 0
    have hcyc : ((matrixLieBracket (Xs 0) (Xs 1)) * Xs 0).trace = 0 := by
      rw [matrixLieBracket_def, sub_mul, Matrix.trace_sub, mul_assoc,
        Matrix.trace_mul_comm (Xs 0) (Xs 1 * Xs 0), sub_self]
    fin_cases a
    · fin_cases b
      · exact absurd rfl hne
      · have h01 : Xs 0 = Xs 1 := heq
        rw [h01, matrixLieBracket_self, zero_mul, Matrix.trace_zero]
      · have h02 : Xs 0 = Xs 2 := heq
        rw [← h02]
        exact hcyc
    · fin_cases b
      · have h10 : Xs 1 = Xs 0 := heq
        rw [← h10, matrixLieBracket_self, zero_mul, Matrix.trace_zero]
      · exact absurd rfl hne
      · have h12 : Xs 1 = Xs 2 := heq
        rw [trace_lieBracket_mul_eq_mul_lieBracket, h12, matrixLieBracket_self,
          mul_zero, Matrix.trace_zero]
    · fin_cases b
      · have h20 : Xs 2 = Xs 0 := heq
        rw [h20]
        exact hcyc
      · have h21 : Xs 2 = Xs 1 := heq
        rw [trace_lieBracket_mul_eq_mul_lieBracket, h21, matrixLieBracket_self,
          mul_zero, Matrix.trace_zero]
      · exact absurd rfl hne

/-- **Six-Term Chevalley–Eilenberg $3$-Cocycle Theorem** for `lazardCartanThree`:
$(\delta c_3)(X_0, X_1, X_2, X_3) = 0$ identically on $\mathfrak{gl}_n(\mathbb{Z}_p)$
(`\label{thm:clc-cartan-cocycle}`). -/
theorem lazardCartanThree_chevalley_cocycle (p n : ℕ) [Fact p.Prime]
    (X₀ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) ℤ_[p]) :
    let c := fun A B C ↦ (lazardCartanThree p n).eval ![A, B, C]
    c (matrixLieBracket X₀ X₁) X₂ X₃ -
      c (matrixLieBracket X₀ X₂) X₁ X₃ +
      c (matrixLieBracket X₀ X₃) X₁ X₂ +
      c (matrixLieBracket X₁ X₂) X₀ X₃ -
      c (matrixLieBracket X₁ X₃) X₀ X₂ +
      c (matrixLieBracket X₂ X₃) X₀ X₁ = 0 := by
  intro c
  have hc_eq : ∀ A B C, c A B C = ((matrixLieBracket A B) * C).trace := fun _ _ _ ↦ rfl
  simp only [hc_eq]
  have hneg_left : ∀ A B : Matrix (Fin n) (Fin n) ℤ_[p],
      matrixLieBracket (-A) B = -matrixLieBracket A B := fun A B ↦ by
    simp only [matrixLieBracket_def, neg_mul, mul_neg, neg_sub]
    abel
  have hfirst :
      ((matrixLieBracket (matrixLieBracket X₀ X₁) X₂) * X₃).trace -
        ((matrixLieBracket (matrixLieBracket X₀ X₂) X₁) * X₃).trace +
        ((matrixLieBracket (matrixLieBracket X₁ X₂) X₀) * X₃).trace = 0 := by
    have hsw : matrixLieBracket (matrixLieBracket X₀ X₂) X₁ =
        -matrixLieBracket (matrixLieBracket X₂ X₀) X₁ := by
      rw [matrixLieBracket_swap X₂ X₀, hneg_left]
    rw [hsw, neg_mul, Matrix.trace_neg, sub_neg_eq_add, ← Matrix.trace_add, ← Matrix.trace_add,
      ← add_mul, ← add_mul]
    have hjac := matrixLieBracket_jacobi X₀ X₁ X₂
    have hperm : matrixLieBracket (matrixLieBracket X₀ X₁) X₂ +
        matrixLieBracket (matrixLieBracket X₂ X₀) X₁ +
        matrixLieBracket (matrixLieBracket X₁ X₂) X₀ = 0 := by
      rw [← hjac]
      abel
    rw [hperm, zero_mul, Matrix.trace_zero]
  have hsecond :
      ((matrixLieBracket (matrixLieBracket X₀ X₃) X₁) * X₂).trace -
        ((matrixLieBracket (matrixLieBracket X₁ X₃) X₀) * X₂).trace +
        ((matrixLieBracket (matrixLieBracket X₂ X₃) X₀) * X₁).trace = 0 := by
    rw [trace_lieBracket_mul_eq_mul_lieBracket (matrixLieBracket X₀ X₃) X₁ X₂,
      trace_lieBracket_mul_eq_mul_lieBracket (matrixLieBracket X₁ X₃) X₀ X₂,
      trace_lieBracket_mul_eq_mul_lieBracket (matrixLieBracket X₂ X₃) X₀ X₁,
      matrixLieBracket_swap X₃ X₀, neg_mul, Matrix.trace_neg,
      matrixLieBracket_swap X₃ X₁, neg_mul, Matrix.trace_neg,
      matrixLieBracket_swap X₃ X₂, neg_mul, Matrix.trace_neg,
      trace_lieBracket_mul_eq_mul_lieBracket X₃ X₀ (matrixLieBracket X₁ X₂),
      trace_lieBracket_mul_eq_mul_lieBracket X₃ X₁ (matrixLieBracket X₀ X₂),
      trace_lieBracket_mul_eq_mul_lieBracket X₃ X₂ (matrixLieBracket X₀ X₁),
      matrixLieBracket_swap X₂ X₀,
      matrixLieBracket_swap (matrixLieBracket X₁ X₂) X₀,
      matrixLieBracket_swap (-matrixLieBracket X₂ X₀) X₁,
      matrixLieBracket_swap (matrixLieBracket X₀ X₁) X₂,
      hneg_left (matrixLieBracket X₂ X₀) X₁, neg_neg, mul_neg, mul_neg,
      Matrix.trace_neg, Matrix.trace_neg, neg_neg, neg_neg]
    have hjac := matrixLieBracket_jacobi X₀ X₁ X₂
    have hsum :
        (X₃ * matrixLieBracket (matrixLieBracket X₁ X₂) X₀).trace +
          (X₃ * matrixLieBracket (matrixLieBracket X₂ X₀) X₁).trace +
          (X₃ * matrixLieBracket (matrixLieBracket X₀ X₁) X₂).trace = 0 := by
      rw [← Matrix.trace_add, ← Matrix.trace_add, ← mul_add, ← mul_add]
      have hperm :
          matrixLieBracket (matrixLieBracket X₁ X₂) X₀ +
            matrixLieBracket (matrixLieBracket X₂ X₀) X₁ +
            matrixLieBracket (matrixLieBracket X₀ X₁) X₂ = 0 := by
        rw [← hjac]
        abel
      rw [hperm, mul_zero, Matrix.trace_zero]
    rw [← hsum]
    abel
  calc c (matrixLieBracket X₀ X₁) X₂ X₃ -
        c (matrixLieBracket X₀ X₂) X₁ X₃ +
        c (matrixLieBracket X₀ X₃) X₁ X₂ +
        c (matrixLieBracket X₁ X₂) X₀ X₃ -
        c (matrixLieBracket X₁ X₃) X₀ X₂ +
        c (matrixLieBracket X₂ X₃) X₀ X₁
      = (((matrixLieBracket (matrixLieBracket X₀ X₁) X₂) * X₃).trace -
          ((matrixLieBracket (matrixLieBracket X₀ X₂) X₁) * X₃).trace +
          ((matrixLieBracket (matrixLieBracket X₁ X₂) X₀) * X₃).trace) +
        (((matrixLieBracket (matrixLieBracket X₀ X₃) X₁) * X₂).trace -
          ((matrixLieBracket (matrixLieBracket X₁ X₃) X₀) * X₂).trace +
          ((matrixLieBracket (matrixLieBracket X₂ X₃) X₀) * X₁).trace) := by
          simp only [hc_eq]
          abel
    _ = 0 := by rw [hfirst, hsecond, add_zero]

/-- Level-$m$ congruence determinant homomorphism from $\mathrm{GL}_n(\mathbb{Z}_p)$ into
$(\mathbb{Z}/p^m\mathbb{Z})^\times$ (`\label{def:clc-det-tower}`). -/
@[expose] def padicDetTowerHom (p n m : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[p] →* (ZMod (p ^ m))ˣ :=
  (Matrix.GeneralLinearGroup.det).comp (padicGlLevelHom p n m)

/-- Compatibility of `padicDetTowerHom` with `Matrix.GeneralLinearGroup.det` via
`PadicInt.toZModPow m` (`\label{thm:clc-det-linearization}`). -/
theorem padicDetTowerHom_eq_unitsMap_det (p n m : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    padicDetTowerHom p n m g =
      Units.map (PadicInt.toZModPow m).toMonoidHom (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  change (padicMatrixLevelHom p n m g.val).det = PadicInt.toZModPow m g.val.det
  exact ((PadicInt.toZModPow m).map_det g.val).symm

private theorem finset_prod_one_add_mul_linear {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a : R) (f : ι → R) :
    ∃ r : R, (∏ i ∈ s, (1 + a * f i)) = 1 + a * (∑ i ∈ s, f i) + a ^ 2 * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨r₀, hr₀⟩ := ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, hr₀]
    exact ⟨f j * (∑ i ∈ s, f i) + r₀ + a * f j * r₀, by ring⟩

private theorem dvd_sq_prod_of_perm_ne_one {R : Type*} [CommRing R] {n : ℕ}
    (a : R) (X : Matrix (Fin n) (Fin n) R)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ r : R, (∏ i : Fin n, (1 + a • X) (σ i) i) = a ^ 2 * r := by
  have hex : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
    by_contra hall
    exact hσ (Equiv.ext fun i ↦ Classical.not_not.mp (not_exists.mp hall i))
  obtain ⟨i₁, hi₁⟩ := hex
  let i₂ : Fin n := σ i₁
  have hne₁₂ : i₁ ≠ i₂ := hi₁.symm
  have hi₂ : σ i₂ ≠ i₂ := by
    intro heq
    exact hi₁ (σ.injective heq)
  have hval₁ : (1 + a • X) (σ i₁) i₁ = a * X (σ i₁) i₁ := by
    simp [hi₁]
  have hval₂ : (1 + a • X) (σ i₂) i₂ = a * X (σ i₂) i₂ := by
    simp [hi₂]
  let rest : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
  have hi₁_mem : i₁ ∈ Finset.univ := Finset.mem_univ i₁
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
    Finset.mem_erase.mpr ⟨hne₁₂.symm, Finset.mem_univ i₂⟩
  have hprod :
      (∏ i : Fin n, (1 + a • X) (σ i) i) =
        (1 + a • X) (σ i₁) i₁ *
          ((1 + a • X) (σ i₂) i₂ * ∏ i ∈ rest, (1 + a • X) (σ i) i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (1 + a • X) (σ i) i) hi₁_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ (1 + a • X) (σ i) i) hi₂_mem]
  rw [hprod, hval₁, hval₂]
  exact ⟨X (σ i₁) i₁ * X (σ i₂) i₂ * ∏ i ∈ rest, (1 + a • X) (σ i) i, by ring⟩

/-- **Universal Quadratic Determinant Linearization**: over any commutative ring $R$,
$\det(I + a X) = 1 + a\,\mathrm{tr}(X) + a^2 r$ for some $r \in R$
(`\label{thm:clc-det-linearization}`). -/
theorem det_one_add_smul_linearization {R : Type*} [CommRing R] {n : ℕ}
    (a : R) (X : Matrix (Fin n) (Fin n) R) :
    ∃ rem : R, (1 + a • X).det = 1 + a * X.trace + a ^ 2 * rem := by
  rw [Matrix.det_apply]
  have hid_mem : (1 : Equiv.Perm (Fin n)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) :=
    Finset.mem_univ 1
  rw [← Finset.add_sum_erase Finset.univ _ hid_mem]
  have hid_term :
      ∃ r₁ : R,
        Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) •
            (∏ i : Fin n, (1 + a • X) ((1 : Equiv.Perm (Fin n)) i) i) =
          1 + a * X.trace + a ^ 2 * r₁ := by
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hdiag : ∀ i : Fin n, (1 + a • X) i i = 1 + a * X i i := fun i ↦ by
      simp
    simp_rw [hdiag]
    obtain ⟨r₁, hr₁⟩ := finset_prod_one_add_mul_linear Finset.univ a (fun i ↦ X i i)
    exact ⟨r₁, hr₁⟩
  let sNonId : Finset (Equiv.Perm (Fin n)) := Finset.univ.erase 1
  have h_each : ∀ σ : sNonId,
      ∃ r : R,
        (Equiv.Perm.sign σ.1 • ∏ i : Fin n, (1 + a • X) (σ.1 i) i) = a ^ 2 * r := by
    intro σ
    have hne : σ.1 ≠ 1 := (Finset.mem_erase.mp σ.2).1
    obtain ⟨r, hr⟩ := dvd_sq_prod_of_perm_ne_one a X hne
    refine ⟨((Equiv.Perm.sign σ.1 : ℤ) : R) * r, ?_⟩
    rw [Units.smul_def, hr, zsmul_eq_mul]
    ring
  choose f hf using h_each
  have hrest_eq :
      (∑ σ ∈ sNonId, Equiv.Perm.sign σ • ∏ i : Fin n, (1 + a • X) (σ i) i) =
        a ^ 2 * (∑ σ : sNonId, f σ) := by
    rw [← Finset.sum_attach sNonId, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact hf σ
  obtain ⟨r₁, hr₁⟩ := hid_term
  refine ⟨r₁ + ∑ σ : sNonId, f σ, ?_⟩
  change Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) •
      (∏ i : Fin n, (1 + a • X) ((1 : Equiv.Perm (Fin n)) i) i) +
    (∑ σ ∈ sNonId, Equiv.Perm.sign σ • ∏ i : Fin n, (1 + a • X) (σ i) i) =
    1 + a * X.trace + a ^ 2 * (r₁ + ∑ σ : sNonId, f σ)
  rw [hr₁, hrest_eq]
  ring

/-- **Mod-$p^{2m}$ Determinant-to-Trace Linearization on $\Gamma_n(\mathbb{Z}_p, p^m)$**:
$\det(I + p^m X) \equiv 1 + p^m \mathrm{tr}(X) \pmod{p^{2m}}$ for all $m \ge 1$
(`\label{thm:clc-det-linearization}`). -/
theorem det_principalCongruenceUnit_mod_two_m (p n m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    PadicInt.toZModPow (2 * m)
        ((Matrix.GeneralLinearGroup.det (principalCongruenceUnit p n m hm X) : ℤ_[p]ˣ) : ℤ_[p]) =
      1 + ((p : ZMod (p ^ (2 * m))) ^ m) * PadicInt.toZModPow (2 * m) X.trace := by
  change PadicInt.toZModPow (2 * m) (principalCongruenceUnit p n m hm X).val.det = _
  rw [principalCongruenceUnit_val]
  obtain ⟨rem, hrem⟩ := det_one_add_smul_linearization ((p : ℤ_[p]) ^ m) X
  rw [hrem, map_add, map_add, map_one, map_mul, map_mul, map_pow, map_natCast]
  have hsq_zero : PadicInt.toZModPow (2 * m) (((p : ℤ_[p]) ^ m) ^ 2) = 0 := by
    rw [← pow_mul, mul_comm m 2, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [hsq_zero, zero_mul, add_zero]

/-! ### 5. Concrete Ground Realizations at $p = 3, 5, 7$ and Non-Abelian Tower Sharpness -/

/-- Upper-triangular $2 \times 2$ elementary matrix $E_{01} = \bigl(\begin{smallmatrix} 0 & 1 \\
0 & 0 \end{smallmatrix}\bigr)$ (`\label{def:clc-ground-matrices}`). -/
@[expose] def elementaryUpperTwo (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Lower-triangular $2 \times 2$ elementary matrix $E_{10} = \bigl(\begin{smallmatrix} 0 & 0 \\
1 & 0 \end{smallmatrix}\bigr)$ (`\label{def:clc-ground-matrices}`). -/
@[expose] def elementaryLowerTwo (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- Diagonal $2 \times 2$ Cartan element $H = \bigl(\begin{smallmatrix} 1 & 0 \\
0 & -1 \end{smallmatrix}\bigr)$ (`\label{def:clc-ground-matrices}`). -/
@[expose] def diagCartanTwo (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- $\mathfrak{sl}_2$ bracket relation $[E_{01}, E_{10}] = \mathrm{diag}(1, -1)$
(`\label{prop:clc-ground-realizations}`). -/
theorem lieBracket_elementaryTwo_eq_diag (R : Type*) [Ring R] :
    matrixLieBracket (elementaryUpperTwo R) (elementaryLowerTwo R) = diagCartanTwo R := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    · simp [matrixLieBracket, elementaryUpperTwo, elementaryLowerTwo, diagCartanTwo]
    · simp [matrixLieBracket, elementaryUpperTwo, elementaryLowerTwo, diagCartanTwo]
  · fin_cases j
    · simp [matrixLieBracket, elementaryUpperTwo, elementaryLowerTwo, diagCartanTwo]
    · simp [matrixLieBracket, elementaryUpperTwo, elementaryLowerTwo, diagCartanTwo]

private theorem map_elementary_two {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (elementaryUpperTwo R) = elementaryUpperTwo S ∧
      f.mapMatrix (elementaryLowerTwo R) = elementaryLowerTwo S := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · fin_cases i
    · fin_cases j
      · simp [elementaryUpperTwo]
      · simp [elementaryUpperTwo]
    · fin_cases j
      · simp [elementaryUpperTwo]
      · simp [elementaryUpperTwo]
  · fin_cases i
    · fin_cases j
      · simp [elementaryLowerTwo]
      · simp [elementaryLowerTwo]
    · fin_cases j
      · simp [elementaryLowerTwo]
      · simp [elementaryLowerTwo]

private theorem cartanThree_eval_sl2_basis (p : ℕ) [Fact p.Prime] :
    (lazardCartanThree p 2).eval
        ![elementaryUpperTwo ℤ_[p], elementaryLowerTwo ℤ_[p], diagCartanTwo ℤ_[p]] = 2 := by
  rw [lazardCartanThree_eval]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lieBracket_elementaryTwo_eq_diag]
  simp only [diagCartanTwo, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem graded_elementaryUpper_ne_one (p : ℕ) [hp : Fact p.Prime] :
    gradedCongruenceHom p 2 1 le_rfl
        ⟨principalCongruenceUnit p 2 1 le_rfl (elementaryUpperTwo ℤ_[p]),
          principalCongruenceUnit_mem_kernel p 2 1 le_rfl _⟩ ≠ 1 := by
  rw [gradedCongruenceHom_principal]
  intro h1
  have hmat : PadicInt.toZMod.mapMatrix (elementaryUpperTwo ℤ_[p]) = 0 :=
    Multiplicative.ofAdd.injective h1
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (ne_of_gt hp.out.one_lt)
  have hent := congrFun (congrFun hmat 0) 1
  simp [elementaryUpperTwo] at hent

private theorem det_principal_id_two_mod_sq (p : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow 2
        ((Matrix.GeneralLinearGroup.det
          (principalCongruenceUnit p 2 1 le_rfl (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) : ℤ_[p]ˣ) :
            ℤ_[p]) =
      1 + (p : ZMod (p ^ 2)) * 2 := by
  have hlin := det_principalCongruenceUnit_mod_two_m p 2 1 le_rfl (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]).trace = ((2 : ℕ) : ℤ_[p]) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  change PadicInt.toZModPow (2 * 1) _ = 1 + (p : ZMod (p ^ (2 * 1))) * 2
  rw [hlin, htr, pow_one, map_natCast]
  rfl

/-- Concrete ground realization of Wagoner's congruence tower, Cartan $3$-cocycle, and mod-$9$
determinant-trace linearization over $\mathbb{Z}_3$ (`\label{prop:clc-ground-realizations}`). -/
theorem ground_congruence_prime_three :
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    gradedCongruenceHom 3 2 1 le_rfl
        ⟨principalCongruenceUnit 3 2 1 le_rfl (elementaryUpperTwo ℤ_[3]),
          principalCongruenceUnit_mem_kernel 3 2 1 le_rfl _⟩ ≠ 1 ∧
      (lazardCartanThree 3 2).eval
        ![elementaryUpperTwo ℤ_[3], elementaryLowerTwo ℤ_[3], diagCartanTwo ℤ_[3]] = 2 ∧
      PadicInt.toZModPow 2
        ((Matrix.GeneralLinearGroup.det
          (principalCongruenceUnit 3 2 1 le_rfl (1 : Matrix (Fin 2) (Fin 2) ℤ_[3])) : ℤ_[3]ˣ) :
            ℤ_[3]) = (7 : ZMod 9) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨graded_elementaryUpper_ne_one 3, cartanThree_eval_sl2_basis 3, ?_⟩
  rw [det_principal_id_two_mod_sq 3]
  norm_num

/-- Concrete ground realization of Wagoner's congruence tower, Cartan $3$-cocycle, and mod-$25$
determinant-trace linearization over $\mathbb{Z}_5$ (`\label{prop:clc-ground-realizations}`). -/
theorem ground_congruence_prime_five :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hlt hdvd ↦ by
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · omega⟩⟩
    gradedCongruenceHom 5 2 1 le_rfl
        ⟨principalCongruenceUnit 5 2 1 le_rfl (elementaryUpperTwo ℤ_[5]),
          principalCongruenceUnit_mem_kernel 5 2 1 le_rfl _⟩ ≠ 1 ∧
      (lazardCartanThree 5 2).eval
        ![elementaryUpperTwo ℤ_[5], elementaryLowerTwo ℤ_[5], diagCartanTwo ℤ_[5]] = 2 ∧
      PadicInt.toZModPow 2
        ((Matrix.GeneralLinearGroup.det
          (principalCongruenceUnit 5 2 1 le_rfl (1 : Matrix (Fin 2) (Fin 2) ℤ_[5])) : ℤ_[5]ˣ) :
            ℤ_[5]) = (11 : ZMod 25) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨graded_elementaryUpper_ne_one 5, cartanThree_eval_sl2_basis 5, ?_⟩
  rw [det_principal_id_two_mod_sq 5]
  norm_num

/-- Concrete ground realization of Wagoner's coherent congruence thread, graded quotient
cardinality $7^4 = 2401$, and mod-$49$ determinant-trace linearization over $\mathbb{Z}_7$
(`\label{prop:clc-ground-realizations}`). -/
theorem ground_congruence_prime_seven :
    have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hlt hdvd ↦ by
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega⟩⟩
    padicGlToThread 7 2
        (principalCongruenceUnit 7 2 1 le_rfl (elementaryUpperTwo ℤ_[7])) ∈
      coherentGlThreadSubgroup 7 2 ∧
      Nat.card
        (padicCongruenceKernel 7 2 1 ⧸
          (padicCongruenceKernel 7 2 2).comap (padicCongruenceKernel 7 2 1).subtype) = 2401 ∧
      PadicInt.toZModPow 2
        ((Matrix.GeneralLinearGroup.det
          (principalCongruenceUnit 7 2 1 le_rfl (1 : Matrix (Fin 2) (Fin 2) ℤ_[7])) : ℤ_[7]ˣ) :
            ℤ_[7]) = (15 : ZMod 49) := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨isCoherentGlThread_padicGlToThread 7 2 _, ?_, ?_⟩
  · rw [card_gradedCongruenceQuot_eq 7 2 1 le_rfl]
    norm_num
  · rw [det_principal_id_two_mod_sq 7]
    norm_num

/-- **Non-Abelian Congruence Filtration Sharpness**: for every prime $p$, the level-$1$ elements
$u = I + p E_{01}$ and $v = I + p E_{10}$ in $\Gamma_2(\mathbb{Z}_p, p)$ satisfy
$u v u^{-1} v^{-1} \in \Gamma_2(\mathbb{Z}_p, p^2)$ yet
$u v u^{-1} v^{-1} \notin \Gamma_2(\mathbb{Z}_p, p^3)$, proving that
$\Gamma_2(\mathbb{Z}_p, p) / \Gamma_2(\mathbb{Z}_p, p^3)$ is genuinely non-abelian
(`\label{thm:clc-nonabelian-sharpness}`). -/
theorem not_abelian_congruence_kernel_mod_cube (p : ℕ) [hp : Fact p.Prime] :
    let u := principalCongruenceUnit p 2 1 le_rfl (elementaryUpperTwo ℤ_[p])
    let v := principalCongruenceUnit p 2 1 le_rfl (elementaryLowerTwo ℤ_[p])
    u * v * u⁻¹ * v⁻¹ ∈ padicCongruenceKernel p 2 2 ∧
      u * v * u⁻¹ * v⁻¹ ∉ padicCongruenceKernel p 2 3 := by
  intro u v
  have hmem2 : u * v * u⁻¹ * v⁻¹ ∈ padicCongruenceKernel p 2 (1 + 1) :=
    commutator_mem_padicCongruenceKernel_add p 2 1 1 le_rfl le_rfl
      (principalCongruenceUnit_mem_kernel p 2 1 le_rfl _)
      (principalCongruenceUnit_mem_kernel p 2 1 le_rfl _)
  refine ⟨hmem2, fun hmem3 ↦ ?_⟩
  have hker :
      (⟨u * v * u⁻¹ * v⁻¹, hmem2⟩ : padicCongruenceKernel p 2 (1 + 1)) ∈
        (gradedCongruenceHom p 2 (1 + 1) (by omega)).ker := by
    rw [ker_gradedCongruenceHom_eq p 2 (1 + 1) (by omega), Subgroup.mem_comap]
    exact hmem3
  rw [MonoidHom.mem_ker] at hker
  have hbr := gradedCongruenceHom_commutator_eq_lieBracket p 2 1 1 le_rfl le_rfl
    (elementaryUpperTwo ℤ_[p]) (elementaryLowerTwo ℤ_[p])
  dsimp only [] at hbr
  rw [hbr] at hker
  have hzero :
      matrixLieBracket
          (PadicInt.toZMod.mapMatrix (elementaryUpperTwo ℤ_[p]))
          (PadicInt.toZMod.mapMatrix (elementaryLowerTwo ℤ_[p])) = 0 :=
    congrArg Multiplicative.toAdd hker
  have hmap := map_elementary_two (PadicInt.toZMod (p := p))
  rw [hmap.1, hmap.2, lieBracket_elementaryTwo_eq_diag (ZMod p)] at hzero
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (ne_of_gt hp.out.one_lt)
  have hent := congrFun (congrFun hzero 0) 0
  simp [diagCartanTwo] at hent

end PaperLib.NumberTheory.Iwasawa.WagonerPadicK.ContinuousLazardChern
