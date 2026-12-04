/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PolynomialFunctor.SchurFunctor
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Modular Exterior-Power Splittings, Coroot Bounds, and Littlewood's Hook Partition

This module develops three reusable components for modular polynomial functors and plethysm,
proved unconditionally under standard Lean axioms:

1. **Modular exterior-power direct-summand splitting**: when $k! \in R^\times$ (in particular in
   prime characteristic $p > k$), `PaperLib.exteriorPower.sectionOfIsUnit` ($\frac{1}{k!}
   \mathrm{toTensorPower}$) naturally splits `exteriorPower.fromTensorPower` ($V^{\otimes k} \to
   \bigwedge^k V$), identifying $\mathbb{S}_{\mathrm{sgn}_k}(V) \simeq_R \bigwedge^k V$ via
   `PaperLib.Representation.schurFunctorSignEquivExteriorPower`, whereas over $\mathbb{F}_2$
   `exteriorPower.fromTensorPower` annihilates $e_0 \otimes e_1 - e_1 \otimes e_0$.
2. **Type-$A$ highest-weight coroot pairing bound**: on $\mathrm{Fin}\,n \to \mathbb{Z}$, any
   dominant partition $\lambda$ of weight $d$ satisfies
   $1 \le (\lambda_i - \lambda_j) + (j - i) \le d + n - 1$ for $i < j$, attaining $d + n - 1$ at
   $(d, 0, \dots, 0)$ ($2d - 1$ at $n = d$).
3. **Littlewood's doubled Frobenius-hook partition $2[\lambda]$**:
   `PaperLib.YoungDiagram.doubledHookDiagram` realizes Frobenius coordinates $(l_i \mid l_i - 1)$
   with $|2[\lambda]| = 2 \sum l_i$, diagonal hook lengths $2l_i$, row weights
   `PaperLib.YoungDiagram.doubledHookWeights`, sharp distinct-part threshold
   $k \ge g(g - 1)/2 + 1$, and explicit evaluations for $[5, 3, 1]$ and $g = 2, 3, 4$.

## Main definitions

* `PaperLib.exteriorPower.sectionOfIsUnit`: normalized $R$-linear antisymmetrizer section
  $\bigwedge^k V \to V^{\otimes k}$ when $k! \in R^\times$.
* `PaperLib.Representation.signPermRep`: one-dimensional sign representation of $\mathfrak{S}_k$.
* `PaperLib.Representation.schurFunctorSignEquivExteriorPower`: natural $R$-linear isomorphism
  $\mathbb{S}_{\mathrm{sgn}_k}(V) \simeq_R \bigwedge^k V$ when $k! \in R^\times$.
* `PaperLib.Representation.glCorootShiftPairing`,
  `PaperLib.Representation.IsTypeADominantPartition`,
  `PaperLib.Representation.IsTypeAPSmall`,
  `PaperLib.Representation.typeATopPartitionWeight`: shifted Type-$A$ coroot pairing, dominant
  partitions of weight $d$, $p$-smallness, and the top dominant partition $(d, 0, \dots, 0)$.
* `PaperLib.YoungDiagram.doubledHookDiagram`, `PaperLib.YoungDiagram.doubledHookWeights`:
  Littlewood's doubled Frobenius-hook Young diagram $2[\lambda]$ and its $g$-tuple of row weights.

## Main results

* `PaperLib.exteriorPower.isUnit_factorial_of_lt_charP`,
  `PaperLib.exteriorPower.fromTensorPower_comp_sectionOfIsUnit`,
  `PaperLib.exteriorPower.isCompl_range_sectionOfIsUnit_ker_fromTensorPower`,
  `PaperLib.exteriorPower.sectionOfIsUnit_comp_map`,
  `PaperLib.Representation.schurFunctorSignEquivExteriorPower_map`,
  `PaperLib.exteriorPower.fromTensorPower_sectionOfIsUnit_zmod_three`,
  `PaperLib.exteriorPower.fromTensorPower_antisymm_zmod_two`:
  modular exterior-power splitting, sign Schur-functor natural isomorphism, characteristic-$3$
  splitting, and characteristic-$2$ obstruction.
* `PaperLib.Representation.glCorootShiftPairing_typeATopPartitionWeight_max`,
  `PaperLib.Representation.one_le_glCorootShiftPairing_of_isTypeADominantPartition`,
  `PaperLib.Representation.glCorootShiftPairing_le_of_isTypeADominantPartition`,
  `PaperLib.Representation.isTypeAPSmall_of_isTypeADominantPartition`,
  `PaperLib.Representation.isTypeAPSmall_of_isTypeADominantPartition_of_le`,
  `PaperLib.Representation.not_isTypeAPSmall_two_two`,
  `PaperLib.Representation.isTypeADominantPartition_rowLen`:
  sharp Type-$A$ coroot pairing bounds and $p$-smallness threshold.
* `PaperLib.YoungDiagram.card_doubledHookDiagram`,
  `PaperLib.YoungDiagram.rowLen_doubledHookDiagram_of_lt`,
  `PaperLib.YoungDiagram.colLen_doubledHookDiagram_of_lt`,
  `PaperLib.YoungDiagram.hookLength_doubledHookDiagram_diag`,
  `PaperLib.YoungDiagram.sum_doubledHookWeights`,
  `PaperLib.YoungDiagram.last_doubledHookWeights_pos_iff`,
  `PaperLib.YoungDiagram.exists_strict_partition_of_le_triangle`,
  `PaperLib.YoungDiagram.forall_last_doubledHookWeights_pos_iff`,
  `PaperLib.YoungDiagram.doubledHookWeights_five_three_one`,
  `PaperLib.YoungDiagram.doubledHookWeights_g2`,
  `PaperLib.YoungDiagram.doubledHookWeights_g3`,
  `PaperLib.YoungDiagram.doubledHookWeights_g4`:
  cardinality, row/column lengths, diagonal hook lengths, sharp distinct-part threshold, and
  explicit tables for Littlewood's doubled Frobenius-hook partitions.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. XVIII–XIX,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Springer,
  Ch. 6.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  (1972), Graduate Texts in Mathematics 9, Springer-Verlag, New York-Berlin, Ch. III, MR323842.
* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Springer-Verlag,
  Berlin, Chapters II–III, doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials* (1995), 2nd ed., Oxford University
  Press, Ch. I, Sections 1 & 8.

## Tags

exterior power, polynomial functor, Schur functor, plethysm, coroot pairing, Young diagram,
Littlewood partition
-/

public section

open scoped TensorProduct BigOperators

namespace PaperLib

/-! ### Modular Exterior-Power Direct-Summand Splitting -/

namespace exteriorPower

open _root_.exteriorPower (alternatingMapLinearEquiv alternatingMapLinearEquiv_apply_ιMulti
  fromTensorPower fromTensorPower_comp_toTensorPower fromTensorPower_tprod linearMap_ext map
  toTensorPower toTensorPower_apply_ιMulti toTensorPower_comp_fromTensorPower
  toTensorPower_comp_map ιMulti ιMulti_ne_zero_iff)

/-- In a ring `R` of prime characteristic `p`, `k!` is a unit whenever `k < p`. -/
theorem isUnit_factorial_of_lt_charP {R : Type*} [Ring R] {p k : ℕ}
    (hp : Nat.Prime p) [CharP R p] (hk : k < p) : IsUnit (k.factorial : R) :=
  have : Fact (Nat.Prime p) := ⟨hp⟩
  (IsUnit.natCast_factorial_iff_of_charP p).mpr hk

section Splitting

universe u v w
variable {R : Type u} {V : Type v} {W : Type w}
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Functorial $R$-linear section `(k!)⁻¹ • toTensorPower` of `exteriorPower.fromTensorPower`
when `(k.factorial : R)` is invertible. -/
noncomputable def sectionOfIsUnit (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    ⋀[R]^k V →ₗ[R] ⨂[R]^k V :=
  ((hk.unit⁻¹ : Rˣ) : R) • toTensorPower R V k

/-- Definitional expansion of `PaperLib.exteriorPower.sectionOfIsUnit`. -/
theorem sectionOfIsUnit_def (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    sectionOfIsUnit (V := V) k hk = ((hk.unit⁻¹ : Rˣ) : R) • toTensorPower R V k := by
  rfl

/-- Evaluation of `PaperLib.exteriorPower.sectionOfIsUnit` on a wedge generator `ιMulti R k v`. -/
@[simp, grind =]
theorem sectionOfIsUnit_apply_iotaMulti (k : ℕ) (hk : IsUnit (k.factorial : R)) (v : Fin k → V) :
    sectionOfIsUnit k hk (ιMulti R k v) =
      ((hk.unit⁻¹ : Rˣ) : R) • ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • PiTensorProduct.tprod R (fun i ↦ v (σ i)) := by
  rw [sectionOfIsUnit_def, LinearMap.smul_apply, toTensorPower_apply_ιMulti]

/-- `PaperLib.exteriorPower.sectionOfIsUnit` expressed via
`PiTensorProduct.reindexRepresentation`. -/
theorem sectionOfIsUnit_apply_iotaMulti_reindex (k : ℕ) (hk : IsUnit (k.factorial : R))
    (v : Fin k → V) :
    sectionOfIsUnit k hk (ιMulti R k v) =
      ((hk.unit⁻¹ : Rˣ) : R) • ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : R) •
          PiTensorProduct.reindexRepresentation R V (Fin k) σ (PiTensorProduct.tprod R v) := by
  rw [sectionOfIsUnit_apply_iotaMulti]
  congr 1
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
    (fun σ ↦ Equiv.Perm.sign σ • PiTensorProduct.tprod R (fun i ↦ v (σ i)))).symm.trans
    (Finset.sum_congr rfl fun σ _ ↦ ?_)
  simp only [Equiv.inv_apply, map_inv, Units.smul_def, Int.units_inv_eq_self,
    ← Int.cast_smul_eq_zsmul R, PiTensorProduct.reindexRepresentation_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  rfl

private theorem unit_inv_mul_cast {a : R} (ha : IsUnit a) :
    ((ha.unit⁻¹ : Rˣ) : R) * a = 1 :=
  calc ((ha.unit⁻¹ : Rˣ) : R) * a
    _ = ((ha.unit⁻¹ : Rˣ) : R) * ((ha.unit : Rˣ) : R) := by rw [ha.unit_spec]
    _ = ((ha.unit⁻¹ * ha.unit : Rˣ) : R) := (Units.val_mul _ _).symm
    _ = 1 := by simp

/-- `PaperLib.exteriorPower.sectionOfIsUnit` is a right inverse to
`exteriorPower.fromTensorPower`. -/
@[simp]
theorem fromTensorPower_comp_sectionOfIsUnit (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    fromTensorPower R V k ∘ₗ sectionOfIsUnit k hk = LinearMap.id := by
  rw [sectionOfIsUnit_def, LinearMap.comp_smul, fromTensorPower_comp_toTensorPower,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, unit_inv_mul_cast hk, one_smul]

/-- Pointwise left-inverse identity `fromTensorPower (sectionOfIsUnit x) = x`. -/
@[simp, grind =]
theorem fromTensorPower_sectionOfIsUnit_apply (k : ℕ) (hk : IsUnit (k.factorial : R))
    (x : ⋀[R]^k V) :
    fromTensorPower R V k (sectionOfIsUnit k hk x) = x :=
  LinearMap.congr_fun (fromTensorPower_comp_sectionOfIsUnit k hk) x

/-- Left-inverse property `Function.LeftInverse (fromTensorPower R V k) (sectionOfIsUnit k hk)`. -/
theorem leftInverse_fromTensorPower_sectionOfIsUnit (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    Function.LeftInverse (fromTensorPower R V k) (sectionOfIsUnit k hk) :=
  fromTensorPower_sectionOfIsUnit_apply k hk

/-- Internal direct-sum splitting of `⨂[R]^k V` by `sectionOfIsUnit` and `ker fromTensorPower`. -/
theorem isCompl_range_sectionOfIsUnit_ker_fromTensorPower (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    IsCompl (LinearMap.range (sectionOfIsUnit (V := V) k hk))
      (LinearMap.ker (fromTensorPower R V k)) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro y ⟨⟨x, rfl⟩, hy⟩
    change fromTensorPower R V k (sectionOfIsUnit k hk x) = 0 at hy
    rw [fromTensorPower_sectionOfIsUnit_apply] at hy
    subst hy
    simp
  · intro y _
    rw [(add_sub_cancel (sectionOfIsUnit k hk (fromTensorPower R V k y)) y).symm]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, fromTensorPower_sectionOfIsUnit_apply, sub_self]

/-- Naturality of `PaperLib.exteriorPower.sectionOfIsUnit` with respect to `f : V →ₗ[R] W`. -/
theorem sectionOfIsUnit_comp_map (k : ℕ) (hk : IsUnit (k.factorial : R)) (f : V →ₗ[R] W) :
    sectionOfIsUnit k hk ∘ₗ map k f =
      (PiTensorProduct.map fun _ : Fin k ↦ f) ∘ₗ sectionOfIsUnit k hk := by
  rw [sectionOfIsUnit_def, sectionOfIsUnit_def, LinearMap.smul_comp, LinearMap.comp_smul,
    toTensorPower_comp_map]

/-- Pointwise naturality of `PaperLib.exteriorPower.sectionOfIsUnit` under `f : V →ₗ[R] W`. -/
@[simp, grind =]
theorem sectionOfIsUnit_map_apply (k : ℕ) (hk : IsUnit (k.factorial : R)) (f : V →ₗ[R] W)
    (x : ⋀[R]^k V) :
    sectionOfIsUnit k hk (map k f x) =
      (PiTensorProduct.map fun _ : Fin k ↦ f) (sectionOfIsUnit k hk x) :=
  LinearMap.congr_fun (sectionOfIsUnit_comp_map k hk f) x

end Splitting

/-- Positive `[Nontrivial]` instance: $\bigwedge^2_{\mathbb{Q}}(\mathbb{Q}^2)$ is nontrivial. -/
scoped instance nontrivial_fin_two_rat : Nontrivial (⋀[ℚ]^2 (Fin 2 → ℚ)) :=
  ⟨ιMulti ℚ 2 (Pi.basisFun ℚ (Fin 2)), 0,
    (ιMulti_ne_zero_iff (Pi.basisFun ℚ (Fin 2))).mpr (Pi.basisFun ℚ (Fin 2)).linearIndependent⟩

/-- Positive characteristic-`3` splitting witness: `sectionOfIsUnit` splits `fromTensorPower` on
$\bigwedge^2 (\mathbb{F}_3^2)$. -/
theorem fromTensorPower_sectionOfIsUnit_zmod_three :
    fromTensorPower (ZMod 3) (Fin 2 → ZMod 3) 2 ∘ₗ
      sectionOfIsUnit 2 (isUnit_factorial_of_lt_charP (R := ZMod 3) Nat.prime_three (by decide)) =
      LinearMap.id :=
  fromTensorPower_comp_sectionOfIsUnit 2 _

/-- Characteristic-`2` obstruction: over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, `fromTensorPower`
annihilates $e_0 \otimes e_1 - e_1 \otimes e_0$, whereas $\bigwedge^2 (\mathbb{F}_2^2)$ itself is
nontrivial. -/
theorem fromTensorPower_antisymm_zmod_two :
    let e : Fin 2 → Fin 2 → ZMod 2 := fun i j ↦ if i = j then 1 else 0
    Nontrivial (⋀[ZMod 2]^2 (Fin 2 → ZMod 2)) ∧
      fromTensorPower (ZMod 2) (Fin 2 → ZMod 2) 2
        (PiTensorProduct.tprod (ZMod 2) e -
          PiTensorProduct.tprod (ZMod 2) (fun i ↦ e (Equiv.swap 0 1 i))) = 0 := by
  intro e
  refine ⟨⟨ιMulti (ZMod 2) 2 e, 0, fun h ↦ ?_⟩, ?_⟩
  · let detAlt : (Fin 2 → ZMod 2) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2 := Matrix.detRowAlternating
    have hval := congrArg (alternatingMapLinearEquiv detAlt) h
    simp only [alternatingMapLinearEquiv_apply_ιMulti, map_zero] at hval
    have he : Matrix.of e = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      ext i j
      simp [e, Matrix.one_apply]
    have h1 : detAlt e = 1 := by
      change (Matrix.of e).det = 1
      rw [he, Matrix.det_one]
    exact one_ne_zero (h1 ▸ hval)
  · have hswap :
        ιMulti (ZMod 2) 2 (fun i ↦ e (Equiv.swap 0 1 i)) = -(ιMulti (ZMod 2) 2 e) := by
      simpa only [Function.comp_def] using (ιMulti (ZMod 2) 2).map_swap e Fin.zero_ne_one
    rw [map_sub, fromTensorPower_tprod, fromTensorPower_tprod, hswap, sub_neg_eq_add,
      ← two_smul (ZMod 2)]
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [h2, zero_smul]

end exteriorPower

/-! ### Sign Schur-Functor Identification and Type-$A$ Coroot Bounds -/

namespace Representation

open _root_.Representation (IntertwiningMap SchurFunctor ofLinearCharacter
  ofLinearCharacter_apply)

section SignPermRep

universe u
variable (R : Type u) [CommRing R]

/-- The one-dimensional sign representation of $\mathfrak{S}_k = \mathrm{Perm}(\mathrm{Fin}\,k)$. -/
def signPermRep (k : ℕ) : _root_.Representation R (Equiv.Perm (Fin k)) R :=
  ofLinearCharacter (TauCeti.signLinearCharacter R (Fin k))

/-- Definitional expansion of `PaperLib.Representation.signPermRep`. -/
theorem signPermRep_def (k : ℕ) :
    signPermRep R k = ofLinearCharacter (TauCeti.signLinearCharacter R (Fin k)) := by
  rfl

/-- Evaluation of `PaperLib.Representation.signPermRep` on `σ : Equiv.Perm (Fin k)` and `r : R`. -/
@[simp, grind =]
theorem signPermRep_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (r : R) :
    signPermRep R k σ r = ((Equiv.Perm.sign σ : ℤ) : R) * r := by
  rw [signPermRep_def, ofLinearCharacter_apply, TauCeti.coe_signLinearCharacter_apply]

end SignPermRep

section SignSchurFunctor

universe u v w
variable {R : Type u} {V : Type v} {W : Type w}
  [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private theorem reindex_toTensorPower_apply (k : ℕ) (σ : Equiv.Perm (Fin k)) (x : ⋀[R]^k V) :
    PiTensorProduct.reindexRepresentation R V (Fin k) σ
        (_root_.exteriorPower.toTensorPower R V k x) =
      ((Equiv.Perm.sign σ : ℤ) : R) • _root_.exteriorPower.toTensorPower R V k x := by
  have hlin :
      (PiTensorProduct.reindexRepresentation R V (Fin k) σ ∘ₗ
        _root_.exteriorPower.toTensorPower R V k) =
        (((Equiv.Perm.sign σ : ℤ) : R) • _root_.exteriorPower.toTensorPower R V k) := by
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [LinearMap.coe_compAlternatingMap, Function.comp_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, _root_.exteriorPower.toTensorPower_apply_ιMulti, map_sum,
      Units.smul_def, map_zsmul, PiTensorProduct.reindexRepresentation_apply,
      LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
    simp_rw [← Int.cast_smul_eq_zsmul R]
    rw [Finset.smul_sum]
    refine (Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Equiv.Perm (Fin k) ↦
      ((Equiv.Perm.sign τ : ℤ) : R) • PiTensorProduct.tprod R
        (fun i ↦ v (τ (σ⁻¹ i))))).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    change ((Equiv.Perm.sign (τ * σ) : ℤ) : R) •
        PiTensorProduct.tprod R (fun i ↦ v ((τ * σ) (σ⁻¹ i))) =
      ((Equiv.Perm.sign σ : ℤ) : R) •
        ((Equiv.Perm.sign τ : ℤ) : R) • PiTensorProduct.tprod R (fun i ↦ v (τ i))
    have hfun : (fun i : Fin k ↦ v ((τ * σ) (σ⁻¹ i))) = (fun i : Fin k ↦ v (τ i)) := by
      ext i
      simp
    have hs : ((Equiv.Perm.sign (τ * σ) : ℤ) : R) =
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) := by
      rw [map_mul, Units.val_mul, mul_comm]
      push_cast
      rfl
    rw [hfun, hs, mul_smul]
  exact LinearMap.congr_fun hlin x

private theorem sectionOfIsUnit_comp_fromTensorPower_intertwining (k : ℕ)
    (hk : IsUnit (k.factorial : R)) (Φ : SchurFunctor R (Fin k) V (signPermRep R k)) :
    exteriorPower.sectionOfIsUnit k hk (_root_.exteriorPower.fromTensorPower R V k (Φ 1)) =
      Φ 1 := by
  rw [exteriorPower.sectionOfIsUnit_def, LinearMap.smul_apply, ← LinearMap.comp_apply,
    _root_.exteriorPower.toTensorPower_comp_fromTensorPower, LinearMap.sum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin k ↦ V) σ).toLinearMap) (Φ 1) = Φ 1 := fun σ ↦ by
    change ((Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex R (fun _ : Fin k ↦ V) σ).toLinearMap (Φ 1)) = Φ 1
    rw [← Int.cast_smul_eq_zsmul R, ← PiTensorProduct.reindexRepresentation_apply,
      (IntertwiningMap.isIntertwining (signPermRep R k)
        (PiTensorProduct.reindexRepresentation R V (Fin k)) Φ σ 1).symm,
      signPermRep_apply, ← smul_eq_mul, map_smul, smul_smul]
    have hsq : (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) = 1 := by
      norm_cast
      exact Units.val_mul (Equiv.Perm.sign σ) (Equiv.Perm.sign σ) ▸ by simp
    rw [hsq, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, exteriorPower.unit_inv_mul_cast hk, one_smul]

/-- Natural $R$-linear isomorphism $\mathbb{S}_{\mathrm{sgn}_k}(V) \simeq_R \bigwedge^k V$
when $k! \in R^\times$. -/
noncomputable def schurFunctorSignEquivExteriorPower (k : ℕ) (hk : IsUnit (k.factorial : R)) :
    SchurFunctor R (Fin k) V (signPermRep R k) ≃ₗ[R] ⋀[R]^k V where
  toFun Φ := _root_.exteriorPower.fromTensorPower R V k (Φ 1)
  invFun x :=
    { toLinearMap := LinearMap.id.smulRight (exteriorPower.sectionOfIsUnit k hk x)
      isIntertwining' := fun σ ↦ LinearMap.ext fun r ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
          signPermRep_apply, map_smul, exteriorPower.sectionOfIsUnit_def, LinearMap.smul_apply,
          reindex_toTensorPower_apply, smul_smul]
        ring_nf }
  left_inv Φ := by
    ext
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply,
      sectionOfIsUnit_comp_fromTensorPower_intertwining, one_smul]
    rfl
  right_inv x := by
    simp only [IntertwiningMap.coe_mk, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      exteriorPower.fromTensorPower_sectionOfIsUnit_apply]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Forward evaluation of `PaperLib.Representation.schurFunctorSignEquivExteriorPower`. -/
@[simp, grind =]
theorem schurFunctorSignEquivExteriorPower_apply (k : ℕ) (hk : IsUnit (k.factorial : R))
    (Φ : SchurFunctor R (Fin k) V (signPermRep R k)) :
    schurFunctorSignEquivExteriorPower k hk Φ =
      _root_.exteriorPower.fromTensorPower R V k (Φ 1) := by
  rfl

/-- Inverse evaluation of `PaperLib.Representation.schurFunctorSignEquivExteriorPower`. -/
@[simp, grind =]
theorem schurFunctorSignEquivExteriorPower_symm_apply (k : ℕ) (hk : IsUnit (k.factorial : R))
    (x : ⋀[R]^k V) (r : R) :
    (schurFunctorSignEquivExteriorPower (V := V) k hk).symm x r =
      r • exteriorPower.sectionOfIsUnit k hk x := by
  rfl

/-- Naturality of `schurFunctorSignEquivExteriorPower` with respect to $f : V \to W$. -/
theorem schurFunctorSignEquivExteriorPower_map (k : ℕ) (hk : IsUnit (k.factorial : R))
    (f : V →ₗ[R] W) (Φ : SchurFunctor R (Fin k) V (signPermRep R k)) :
    schurFunctorSignEquivExteriorPower k hk (SchurFunctor.map (signPermRep R k) f Φ) =
      _root_.exteriorPower.map k f (schurFunctorSignEquivExteriorPower k hk Φ) := by
  simp only [schurFunctorSignEquivExteriorPower_apply, SchurFunctor.map_apply_apply]
  exact (LinearMap.congr_fun (_root_.exteriorPower.map_comp_fromTensorPower k f) (Φ 1)).symm

/-- Naturality of `(schurFunctorSignEquivExteriorPower k hk).symm` with respect to $f : V \to W$. -/
theorem schurFunctorSignEquivExteriorPower_symm_map (k : ℕ) (hk : IsUnit (k.factorial : R))
    (f : V →ₗ[R] W) (x : ⋀[R]^k V) :
    (schurFunctorSignEquivExteriorPower (V := W) k hk).symm (_root_.exteriorPower.map k f x) =
      SchurFunctor.map (signPermRep R k) f
        ((schurFunctorSignEquivExteriorPower (V := V) k hk).symm x) := by
  ext
  simp [schurFunctorSignEquivExteriorPower_symm_apply, exteriorPower.sectionOfIsUnit_map_apply]

end SignSchurFunctor

/-! ### Type-$A$ Highest-Weight Coroot Pairing Bound -/

section TypeACorootBound

/-- Shifted Type-$A$ coroot pairing $(\lambda_i - \lambda_j) + (j - i)$ on $\mathrm{Fin}\,n \to
\mathbb{Z}$. -/
def glCorootShiftPairing {n : ℕ} (lam : Fin n → ℤ) (i j : Fin n) : ℤ :=
  (lam i - lam j) + ((j : ℤ) - (i : ℤ))

/-- Definitional formula for `PaperLib.Representation.glCorootShiftPairing`. -/
theorem glCorootShiftPairing_def {n : ℕ} (lam : Fin n → ℤ) (i j : Fin n) :
    glCorootShiftPairing lam i j = (lam i - lam j) + ((j : ℤ) - (i : ℤ)) := by
  rfl

/-- Evaluation of `PaperLib.Representation.glCorootShiftPairing` at the zero weight. -/
@[simp, grind =]
theorem glCorootShiftPairing_zero {n : ℕ} (i j : Fin n) :
    glCorootShiftPairing (0 : Fin n → ℤ) i j = (j : ℤ) - (i : ℤ) := by
  simp [glCorootShiftPairing_def]

/-- Dominant polynomial weight (partition) of weight $d$ in $\mathrm{Fin}\,n \to \mathbb{Z}$. -/
def IsTypeADominantPartition {n : ℕ} (d : ℕ) (lam : Fin n → ℤ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ Antitone lam ∧ ∑ i, lam i = (d : ℤ)

/-- Definitional equality for `PaperLib.Representation.IsTypeADominantPartition`. -/
theorem isTypeADominantPartition_def {n : ℕ} (d : ℕ) (lam : Fin n → ℤ) :
    IsTypeADominantPartition d lam =
      ((∀ i, 0 ≤ lam i) ∧ Antitone lam ∧ ∑ i, lam i = (d : ℤ)) := by
  rfl

/-- Characterization of `PaperLib.Representation.IsTypeADominantPartition` via nonnegativity,
antitonicity, and total weight $d$. -/
theorem isTypeADominantPartition_iff {n : ℕ} (d : ℕ) (lam : Fin n → ℤ) :
    IsTypeADominantPartition d lam ↔
      (∀ i, 0 ≤ lam i) ∧ Antitone lam ∧ ∑ i, lam i = (d : ℤ) :=
  Iff.rfl

/-- Type-$A$ $p$-smallness condition $0 \le (\lambda_i - \lambda_j) + (j - i) \le p$ for
$i < j$. -/
def IsTypeAPSmall {n : ℕ} (p : ℕ) (lam : Fin n → ℤ) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j →
    0 ≤ glCorootShiftPairing lam i j ∧ glCorootShiftPairing lam i j ≤ (p : ℤ)

/-- Definitional equality for `PaperLib.Representation.IsTypeAPSmall`. -/
theorem isTypeAPSmall_def {n : ℕ} (p : ℕ) (lam : Fin n → ℤ) :
    IsTypeAPSmall p lam = (∀ ⦃i j : Fin n⦄, i < j →
      0 ≤ glCorootShiftPairing lam i j ∧ glCorootShiftPairing lam i j ≤ (p : ℤ)) := by
  rfl

/-- Characterization of `PaperLib.Representation.IsTypeAPSmall` in terms of shifted positive-coroot
bounds. -/
theorem isTypeAPSmall_iff {n : ℕ} (p : ℕ) (lam : Fin n → ℤ) :
    IsTypeAPSmall p lam ↔ ∀ ⦃i j : Fin n⦄, i < j →
      0 ≤ glCorootShiftPairing lam i j ∧ glCorootShiftPairing lam i j ≤ (p : ℤ) :=
  Iff.rfl

/-- Top dominant partition weight $\tilde{\lambda} = (d, 0, \dots, 0) \in \mathrm{Fin}\,n \to
\mathbb{Z}$. -/
def typeATopPartitionWeight (n d : ℕ) : Fin n → ℤ := fun i ↦ if i.val = 0 then (d : ℤ) else 0

/-- Definitional formula for `PaperLib.Representation.typeATopPartitionWeight`. -/
theorem typeATopPartitionWeight_def (n d : ℕ) :
    typeATopPartitionWeight n d = fun i ↦ if i.val = 0 then (d : ℤ) else 0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Representation.typeATopPartitionWeight`. -/
@[grind =]
theorem typeATopPartitionWeight_apply (n d : ℕ) (i : Fin n) :
    typeATopPartitionWeight n d i = if i.val = 0 then (d : ℤ) else 0 := by
  rfl

/-- For $n > 0$, `typeATopPartitionWeight n d` is a dominant partition of weight $d$. -/
theorem isTypeADominantPartition_typeATopPartitionWeight {n : ℕ} (hn : 0 < n) (d : ℕ) :
    IsTypeADominantPartition d (typeATopPartitionWeight n d) := by
  refine ⟨fun i ↦ by by_cases hi : i.val = 0 <;> simp [typeATopPartitionWeight_apply, hi],
    fun i j hij ↦ by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [typeATopPartitionWeight_apply, hi, hj]
      · simp only [typeATopPartitionWeight_apply, hi, hj, ↓reduceIte]
        exact Int.natCast_nonneg d
      · have hle : i.val ≤ j.val := hij
        exact absurd (Nat.eq_zero_of_le_zero (hle.trans_eq hj)) hi
      · simp [typeATopPartitionWeight_apply, hi, hj],
    ?_⟩
  have hsum : ∑ i : Fin n, typeATopPartitionWeight n d i =
      ∑ i : Fin n, if i = ⟨0, hn⟩ then (d : ℤ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [typeATopPartitionWeight_apply, Fin.ext_iff]
  rw [hsum, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hnot]

/-- Maximum shifted positive-coroot pairing for $\tilde{\lambda} = (d, 0, \dots, 0)$, attained at
$(0, n - 1)$ whenever $n \ge 2$. -/
theorem glCorootShiftPairing_typeATopPartitionWeight_max {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (∀ ⦃i j : Fin n⦄, i < j →
        glCorootShiftPairing (typeATopPartitionWeight n d) i j ≤ (d : ℤ) + n - 1) ∧
      glCorootShiftPairing (typeATopPartitionWeight n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        (d : ℤ) + n - 1 := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩ <;> rw [glCorootShiftPairing_def]
  · have hj0 : j.val ≠ 0 := by omega
    have hi : typeATopPartitionWeight n d i ≤ (d : ℤ) := by
      by_cases hi0 : i.val = 0 <;> simp [typeATopPartitionWeight_apply, hi0]
    have hj : typeATopPartitionWeight n d j = 0 := by simp [typeATopPartitionWeight_apply, hj0]
    omega
  · have hn1 : n - 1 ≠ 0 := by omega
    simp only [typeATopPartitionWeight_apply, ↓reduceIte, hn1, sub_zero]
    omega

/-- Lower bound $1 \le (\lambda_i - \lambda_j) + (j - i)$ for dominant $\lambda$ and $i < j$. -/
theorem one_le_glCorootShiftPairing_of_isTypeADominantPartition {n d : ℕ} {lam : Fin n → ℤ}
    (hlam : IsTypeADominantPartition d lam) {i j : Fin n} (hij : i < j) :
    1 ≤ glCorootShiftPairing lam i j := by
  rw [glCorootShiftPairing_def]
  have hanti : lam j ≤ lam i := hlam.2.1 hij.le
  omega

/-- Upper bound $(\lambda_i - \lambda_j) + (j - i) \le d + n - 1$ for dominant $\lambda$ of weight
$d$ and $i < j$. -/
theorem glCorootShiftPairing_le_of_isTypeADominantPartition {n d : ℕ} {lam : Fin n → ℤ}
    (hlam : IsTypeADominantPartition d lam) {i j : Fin n} (hij : i < j) :
    glCorootShiftPairing lam i j ≤ (d : ℤ) + n - 1 := by
  rw [glCorootShiftPairing_def, ← Int.ofNat_sub hij.le]
  have hle_d : lam i ≤ (d : ℤ) :=
    (Finset.single_le_sum (fun k _ ↦ hlam.1 k) (Finset.mem_univ i)).trans_eq hlam.2.2
  have hj_nonneg : 0 ≤ lam j := hlam.1 j
  have hdiff : ((j.val - i.val : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by omega
  linarith [hle_d, hj_nonneg, hdiff]

/-- **Type-$A$ $p$-smallness criterion**: every dominant partition of weight $d$ on
$\mathrm{Fin}\,n$ is $p$-small whenever $d + n - 1 \le p$. -/
theorem isTypeAPSmall_of_isTypeADominantPartition {n d p : ℕ} {lam : Fin n → ℤ}
    (hlam : IsTypeADominantPartition d lam) (hp : (d : ℤ) + n - 1 ≤ (p : ℤ)) :
    IsTypeAPSmall p lam := fun _ _ hij ↦
  ⟨(by omega : (0 : ℤ) ≤ 1).trans
    (one_le_glCorootShiftPairing_of_isTypeADominantPartition hlam hij),
   (glCorootShiftPairing_le_of_isTypeADominantPartition hlam hij).trans hp⟩

/-- Specialization at $n \le d$: $p \ge 2d - 1$ implies $p$-smallness for every dominant partition
of weight $d$ on $\mathrm{Fin}\,n$. -/
theorem isTypeAPSmall_of_isTypeADominantPartition_of_le {n d p : ℕ} {lam : Fin n → ℤ}
    (hlam : IsTypeADominantPartition d lam) (hn : n ≤ d) (hp : 2 * d - 1 ≤ p) :
    IsTypeAPSmall p lam :=
  isTypeAPSmall_of_isTypeADominantPartition hlam (by omega)

/-- Sharpness witness: at $n = d = 2$, $(2, 0)$ is $3$-small (`2 * 2 - 1 = 3`) but not $2$-small. -/
theorem not_isTypeAPSmall_two_two :
    IsTypeAPSmall 3 (typeATopPartitionWeight 2 2) ∧
      ¬ IsTypeAPSmall 2 (typeATopPartitionWeight 2 2) := by
  refine ⟨isTypeAPSmall_of_isTypeADominantPartition_of_le
      (isTypeADominantPartition_typeATopPartitionWeight (by omega) 2) le_rfl (by omega), fun h ↦ ?_⟩
  have hmax := (glCorootShiftPairing_typeATopPartitionWeight_max (n := 2) le_rfl 2).2
  have hle := (h (by decide : (0 : Fin 2) < 1)).2
  change glCorootShiftPairing (typeATopPartitionWeight 2 2) 0 1 = (2 : ℤ) + 2 - 1 at hmax
  omega

/-- Bridge from `YoungDiagram`: every $\mu$ with $\ell(\mu) \le n$ and $|\mu| = d$ yields a dominant
partition of weight $d$ on $\mathrm{Fin}\,n$. -/
theorem isTypeADominantPartition_rowLen {n d : ℕ} (μ : YoungDiagram) (hcol : μ.colLen 0 ≤ n)
    (hcard : μ.card = d) :
    IsTypeADominantPartition d (fun i : Fin n ↦ (μ.rowLen i.val : ℤ)) := by
  refine ⟨fun _ ↦ Int.natCast_nonneg _,
    fun i j hij ↦ Int.ofNat_le.mpr (μ.rowLen_anti i.val j.val hij), ?_⟩
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen μ hcol,
    hcard]

end TypeACorootBound

end Representation

/-! ### Littlewood's Doubled Frobenius-Hook Partition $2[\lambda]$ -/

namespace YoungDiagram

open _root_.YoungDiagram (armLength_def card_eq_sum_range_rowLen hookLength_def
  le_rowLen_of_forall_mem legLength_def mem_cells mem_iff_lt_colLen mem_iff_lt_rowLen)

section DoubledHook

private theorem getElem_add_le_of_pairwise_gt {l : List ℕ} (hl : l.Pairwise (· > ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) : l[j] + j ≤ l[i] + i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : i + k < l.length := by omega
    have hstep := (List.pairwise_iff_getElem.mp hl) (i + k) (i + k + 1) hk hj (by omega)
    have hih := ih (by omega) hk
    change l[i + k + 1] + (i + k + 1) ≤ l[i] + i
    omega

private theorem length_le_sum_of_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 < a := hpos a (by simp)
    have htl : tl.length ≤ tl.sum := ih fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

private def doubledHookCells (l : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * l.sum) ×ˢ Finset.range (2 * l.sum)).filter fun c : ℕ × ℕ ↦
    (∃ hr : c.1 < l.length, c.2 < c.1 + 1 + l[c.1]) ∨
      (∃ hc : c.2 < l.length, c.1 < c.2 + l[c.2])

private theorem mem_doubledHookCells_iff {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) {r c : ℕ} :
    (r, c) ∈ doubledHookCells l ↔
      (∃ hr : r < l.length, c < r + 1 + l[r]) ∨ (∃ hc : c < l.length, r < c + l[c]) := by
  have hlen := length_le_sum_of_pos hpos
  rw [doubledHookCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · rcases h with ⟨_, _⟩ | ⟨hc, _⟩
    · omega
    · have hmem := List.le_sum_of_mem (List.getElem_mem hc)
      omega
  · rcases h with ⟨hr, _⟩ | ⟨_, _⟩
    · have hmem := List.le_sum_of_mem (List.getElem_mem hr)
      omega
    · omega

/-- Littlewood's doubled Frobenius-hook Young diagram $2[\lambda]$ attached to a strictly
decreasing list $l$ of positive parts, having Frobenius coordinates $(l_i \mid l_i - 1)$. -/
def doubledHookDiagram (l : List ℕ) (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    _root_.YoungDiagram where
  cells := doubledHookCells l
  isLowerSet := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ ⟨hr' : r' ≤ r, hc' : c' ≤ c⟩ hmem
    rw [Finset.mem_coe, mem_doubledHookCells_iff hpos] at hmem ⊢
    rcases hmem with ⟨hr, _⟩ | ⟨hc, _⟩
    · have hmono := getElem_add_le_of_pairwise_gt hl hr' hr
      exact Or.inl ⟨hr'.trans_lt hr, by omega⟩
    · have hmono := getElem_add_le_of_pairwise_gt hl hc' hc
      exact Or.inr ⟨hc'.trans_lt hc, by omega⟩

/-- Membership characterization for `PaperLib.YoungDiagram.doubledHookDiagram`. -/
theorem mem_doubledHookDiagram {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {r c : ℕ} :
    (r, c) ∈ doubledHookDiagram l hl hpos ↔
      (∃ hr : r < l.length, c < r + 1 + l[r]) ∨ (∃ hc : c < l.length, r < c + l[c]) :=
  mem_doubledHookCells_iff hpos

private theorem mem_doubledHookDiagram_of_le {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {r c : ℕ} (hrc : r ≤ c) :
    (r, c) ∈ doubledHookDiagram l hl hpos ↔ ∃ hr : r < l.length, c < r + 1 + l[r] := by
  rw [mem_doubledHookDiagram hl hpos]
  refine ⟨fun h ↦ h.elim id fun ⟨hc, _⟩ ↦ ⟨hrc.trans_lt hc, ?_⟩, Or.inl⟩
  have hmono := getElem_add_le_of_pairwise_gt hl hrc hc
  have hpos_c := hpos _ (List.getElem_mem hc)
  omega

private theorem mem_doubledHookDiagram_of_lt {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {r c : ℕ} (hcr : c < r) :
    (r, c) ∈ doubledHookDiagram l hl hpos ↔ ∃ hc : c < l.length, r < c + l[c] := by
  rw [mem_doubledHookDiagram hl hpos]
  refine ⟨fun h ↦ h.elim (fun ⟨hr, _⟩ ↦ ⟨Nat.lt_of_lt_of_le hcr (Nat.le_of_lt hr), ?_⟩) id,
    Or.inr⟩
  have hmono := getElem_add_le_of_pairwise_gt hl hcr.le hr
  have hpos_r := hpos _ (List.getElem_mem hr)
  omega

private theorem card_filter_le_doubledHookDiagram {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    ((doubledHookDiagram l hl hpos).cells.filter fun x : ℕ × ℕ ↦ x.1 ≤ x.2).card =
      ∑ r : Fin l.length, (l[r.val] + 1) := by
  let μ := doubledHookDiagram l hl hpos
  let rowEmb (r : Fin l.length) : ℕ ↪ ℕ × ℕ := ⟨fun c ↦ (r.val, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hupper : (μ.cells.filter fun x : ℕ × ℕ ↦ x.1 ≤ x.2) =
      (Finset.univ : Finset (Fin l.length)).biUnion fun r ↦
        (Finset.Ico r.val (r.val + 1 + l[r.val])).map (rowEmb r) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, mem_cells, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_map, Finset.mem_Ico, rowEmb, true_and]
    exact ⟨fun ⟨hm, hrc⟩ ↦ let ⟨hr, hc⟩ := (mem_doubledHookDiagram_of_le hl hpos hrc).mp hm
        ⟨⟨r, hr⟩, c, ⟨hrc, hc⟩, rfl⟩,
      fun ⟨⟨_, hr'⟩, _, ⟨hrc, hc⟩, heq⟩ ↦ let ⟨h1, h2⟩ := Prod.mk.inj heq
        h1 ▸ h2 ▸ ⟨(mem_doubledHookDiagram_of_le hl hpos hrc).mpr ⟨hr', hc⟩, hrc⟩⟩
  rw [hupper, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_map, Nat.card_Ico]
    omega
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨r, c⟩ h₁ h₂
    simp only [Finset.mem_map, rowEmb] at h₁ h₂
    obtain ⟨_, _, h1⟩ := h₁
    obtain ⟨_, _, h2⟩ := h₂
    exact hne (Fin.ext ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))

private theorem card_filter_lt_doubledHookDiagram {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    ((doubledHookDiagram l hl hpos).cells.filter fun x : ℕ × ℕ ↦ x.2 < x.1).card =
      ∑ c : Fin l.length, (l[c.val] - 1) := by
  let μ := doubledHookDiagram l hl hpos
  let colEmb (c : Fin l.length) : ℕ ↪ ℕ × ℕ := ⟨fun r ↦ (r, c.val), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hlower : (μ.cells.filter fun x : ℕ × ℕ ↦ x.2 < x.1) =
      (Finset.univ : Finset (Fin l.length)).biUnion fun c ↦
        (Finset.Ico (c.val + 1) (c.val + l[c.val])).map (colEmb c) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, mem_cells, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_map, Finset.mem_Ico, colEmb, true_and]
    exact ⟨fun ⟨hm, hcr⟩ ↦ let ⟨hc, hr⟩ := (mem_doubledHookDiagram_of_lt hl hpos hcr).mp hm
        ⟨⟨c, hc⟩, r, ⟨hcr, hr⟩, rfl⟩,
      fun ⟨⟨_, hc'⟩, _, ⟨hcr, hr⟩, heq⟩ ↦ let ⟨h1, h2⟩ := Prod.mk.inj heq
        h1 ▸ h2 ▸ ⟨(mem_doubledHookDiagram_of_lt hl hpos hcr).mpr ⟨hc', hr⟩, hcr⟩⟩
  rw [hlower, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hpos_c := hpos _ (List.getElem_mem c.isLt)
    rw [Finset.card_map, Nat.card_Ico]
    omega
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨r, c⟩ h₁ h₂
    simp only [Finset.mem_map, colEmb] at h₁ h₂
    obtain ⟨_, _, h1⟩ := h₁
    obtain ⟨_, _, h2⟩ := h₂
    exact hne (Fin.ext ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm))

/-- Exact cardinality $|2[\lambda]| = 2 \sum_i l_i$. -/
@[simp, grind =]
theorem card_doubledHookDiagram {l : List ℕ} (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (doubledHookDiagram l hl hpos).card = 2 * l.sum := by
  -- Step 1: Partition the cells of `2[λ]` into `{r ≤ c}` and `{c < r}`.
  set μ := doubledHookDiagram l hl hpos
  have hpart : μ.cells = (μ.cells.filter fun x : ℕ × ℕ ↦ x.1 ≤ x.2) ∪
      (μ.cells.filter fun x : ℕ × ℕ ↦ x.2 < x.1) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hm ↦ (le_or_gt r c).elim (fun h ↦ Or.inl ⟨hm, h⟩) (fun h ↦ Or.inr ⟨hm, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (μ.cells.filter fun x : ℕ × ℕ ↦ x.1 ≤ x.2)
      (μ.cells.filter fun x : ℕ × ℕ ↦ x.2 < x.1) := by
    rw [Finset.disjoint_left]
    intro ⟨r, c⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  -- Step 2: Sum upper-triangular rows `(l_i + 1)` and lower-triangular columns `(l_i - 1)`.
  rw [_root_.YoungDiagram.card, hpart, Finset.card_union_of_disjoint hdisj,
    card_filter_le_doubledHookDiagram hl hpos, card_filter_lt_doubledHookDiagram hl hpos,
    ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin l.length, ((l[i.val] + 1) + (l[i.val] - 1)) =
      ∑ i : Fin l.length, 2 * l[i.val] := Finset.sum_congr rfl fun i _ ↦ by
    have hpos_i := hpos _ (List.getElem_mem i.isLt)
    omega
  rw [hsum, ← Finset.mul_sum, Fin.sum_univ_getElem]

private theorem rowLen_eq_iff_forall_mem_notMem (μ : _root_.YoungDiagram) (r m : ℕ) :
    μ.rowLen r = m ↔ (∀ c < m, (r, c) ∈ μ) ∧ (r, m) ∉ μ :=
  ⟨by rintro rfl; exact ⟨fun _ hc ↦ mem_iff_lt_rowLen.mpr hc,
      fun h ↦ (mem_iff_lt_rowLen.mp h).ne rfl⟩,
   fun ⟨hmem, hnot⟩ ↦ le_antisymm (not_lt.mp (mt mem_iff_lt_rowLen.mpr hnot))
     (le_rowLen_of_forall_mem hmem)⟩

/-- Exact row length at index `i < l.length`: `rowLen i = i + 1 + l[i]`. -/
@[simp, grind =]
theorem rowLen_doubledHookDiagram_of_lt {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    (doubledHookDiagram l hl hpos).rowLen i = i + 1 + l[i] := by
  rw [rowLen_eq_iff_forall_mem_notMem]
  refine ⟨fun c hc ↦ (mem_doubledHookDiagram hl hpos).mpr (Or.inl ⟨hi, hc⟩), fun h ↦ ?_⟩
  rcases (mem_doubledHookDiagram hl hpos).mp h with ⟨_, _⟩ | ⟨hc, _⟩
  · omega
  · have hmono := getElem_add_le_of_pairwise_gt hl (by omega : i ≤ i + 1 + l[i]) hc
    omega

/-- Exact column length at index `i < l.length`: `colLen i = i + l[i]`. -/
@[simp, grind =]
theorem colLen_doubledHookDiagram_of_lt {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    (doubledHookDiagram l hl hpos).colLen i = i + l[i] := by
  have h1 : 1 ≤ l[i] := hpos _ (List.getElem_mem hi)
  have hmem : ∀ r < i + l[i], (r, i) ∈ doubledHookDiagram l hl hpos := fun r hr ↦
    (mem_doubledHookDiagram hl hpos).mpr (Or.inr ⟨hi, hr⟩)
  have hnot : (i + l[i], i) ∉ doubledHookDiagram l hl hpos := fun h ↦ by
    rcases (mem_doubledHookDiagram hl hpos).mp h with ⟨hr, _⟩ | ⟨_, _⟩
    · have hmono := getElem_add_le_of_pairwise_gt hl (Nat.le_add_right i l[i]) hr
      have hpos_r := hpos _ (List.getElem_mem hr)
      omega
    · omega
  have hle := not_lt.mp (mt mem_iff_lt_colLen.mpr hnot)
  have hgt := mem_iff_lt_colLen.mp (hmem (i + l[i] - 1) (by omega))
  omega

/-- For `l = a :: tl`, row `0` of `doubledHookDiagram` has length `a + 1`. -/
@[grind =]
theorem rowLen_doubledHookDiagram_zero {a : ℕ} {tl : List ℕ}
    (hl : (a :: tl).Pairwise (· > ·)) (hpos : ∀ x ∈ a :: tl, 0 < x) :
    (doubledHookDiagram (a :: tl) hl hpos).rowLen 0 = a + 1 := by
  rw [rowLen_doubledHookDiagram_of_lt hl hpos (by simp)]
  simp [Nat.add_comm]

/-- For `l = a :: tl`, column `0` of `doubledHookDiagram` has length `a`. -/
@[grind =]
theorem colLen_doubledHookDiagram_zero {a : ℕ} {tl : List ℕ}
    (hl : (a :: tl).Pairwise (· > ·)) (hpos : ∀ x ∈ a :: tl, 0 < x) :
    (doubledHookDiagram (a :: tl) hl hpos).colLen 0 = a := by
  rw [colLen_doubledHookDiagram_of_lt hl hpos (by simp)]
  simp

/-- For `l = a :: tl`, row `g` of `doubledHookDiagram` is empty if and only if `a ≤ g`. -/
@[simp, grind =]
theorem rowLen_doubledHookDiagram_eq_zero_iff {a : ℕ} {tl : List ℕ}
    (hl : (a :: tl).Pairwise (· > ·)) (hpos : ∀ x ∈ a :: tl, 0 < x) (g : ℕ) :
    (doubledHookDiagram (a :: tl) hl hpos).rowLen g = 0 ↔ a ≤ g := by
  have hlt : 0 < (doubledHookDiagram (a :: tl) hl hpos).rowLen g ↔ g < a := by
    rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_doubledHookDiagram_zero hl hpos]
  omega

/-- Main-diagonal hook length formula: `hookLength (i, i) = 2 * l[i]` for `i < l.length`. -/
@[simp, grind =]
theorem hookLength_doubledHookDiagram_diag {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) {i : ℕ} (hi : i < l.length) :
    (doubledHookDiagram l hl hpos).hookLength (i, i) = 2 * l[i] := by
  have hpos_i := hpos _ (List.getElem_mem hi)
  rw [hookLength_def, armLength_def, legLength_def,
    rowLen_doubledHookDiagram_of_lt hl hpos hi, colLen_doubledHookDiagram_of_lt hl hpos hi]
  omega

/-- The `g`-tuple of row lengths of `doubledHookDiagram l hl hpos`. -/
def doubledHookWeights (g : ℕ) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) : Fin g → ℕ :=
  fun r ↦ (doubledHookDiagram l hl hpos).rowLen r.val

/-- Definitional formula for `PaperLib.YoungDiagram.doubledHookWeights`. -/
theorem doubledHookWeights_def (g : ℕ) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) :
    doubledHookWeights g l hl hpos = fun r ↦ (doubledHookDiagram l hl hpos).rowLen r.val := by
  rfl

/-- Evaluation of `PaperLib.YoungDiagram.doubledHookWeights` at row index `r : Fin g`. -/
@[grind =]
theorem doubledHookWeights_apply (g : ℕ) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) (r : Fin g) :
    doubledHookWeights g l hl hpos r = (doubledHookDiagram l hl hpos).rowLen r.val := by
  rfl

/-- Whenever all parts of `l` are at most `g`, the row-length weights sum to `2 * l.sum`. -/
theorem sum_doubledHookWeights {g : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) (hle : ∀ x ∈ l, x ≤ g) :
    ∑ r : Fin g, doubledHookWeights g l hl hpos r = 2 * l.sum := by
  have hcol : (doubledHookDiagram l hl hpos).colLen 0 ≤ g := by
    cases l with
    | nil => rw [← not_lt, ← mem_iff_lt_colLen, mem_doubledHookDiagram hl hpos]; simp
    | cons a tl => rw [colLen_doubledHookDiagram_zero hl hpos]; exact hle a (by simp)
  simp only [doubledHookWeights_apply, Fin.sum_univ_eq_sum_range]
  rw [← card_eq_sum_range_rowLen _ hcol, card_doubledHookDiagram]

/-- For `g ≥ 1` and parts `≤ g`, the last row weight is positive if and only if `g ∈ l`. -/
theorem last_doubledHookWeights_pos_iff {g : ℕ} (hg : 1 ≤ g) {l : List ℕ}
    (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) (hle : ∀ x ∈ l, x ≤ g) :
    1 ≤ doubledHookWeights g l hl hpos ⟨g - 1, Nat.sub_lt hg Nat.zero_lt_one⟩ ↔ g ∈ l := by
  cases l with
  | nil =>
    have h0 : (doubledHookDiagram [] hl hpos).rowLen (g - 1) = 0 :=
      (rowLen_eq_iff_forall_mem_notMem _ _ _).mpr
        ⟨fun _ hc ↦ absurd hc (Nat.not_lt_zero _), by rw [mem_doubledHookDiagram hl hpos]; simp⟩
    simp [doubledHookWeights_apply, h0]
  | cons a tl =>
    rw [doubledHookWeights_apply]
    have ha : a ≤ g := hle a (by simp)
    have hge : 1 ≤ (doubledHookDiagram (a :: tl) hl hpos).rowLen (g - 1) ↔ g = a := by
      have hzero := rowLen_doubledHookDiagram_eq_zero_iff hl hpos (g - 1)
      omega
    refine hge.trans ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    rcases List.mem_cons.mp h with rfl | htl
    · rfl
    · have hgt := (List.pairwise_cons.mp hl).1 g htl
      omega

private theorem triangle_succ (m : ℕ) : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

private theorem sum_le_triangle_of_pairwise_gt {m : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· > ·) → (∀ x ∈ l, x ≤ m) → l.sum ≤ m * (m + 1) / 2
  | [], _, _ => Nat.zero_le _
  | a :: tl, hl, hle => by
    have ha : a ≤ m := hle a (by simp)
    cases a with
    | zero =>
      cases tl with
      | nil => simp
      | cons x _ =>
        have hgt := (List.pairwise_cons.mp hl).1 x (by simp)
        omega
    | succ b =>
      have ih := sum_le_triangle_of_pairwise_gt (m := b) (List.pairwise_cons.mp hl).2 fun x hx ↦ by
        have hgt := (List.pairwise_cons.mp hl).1 x hx
        omega
      have hmono : (b + 1) * (b + 2) / 2 ≤ m * (m + 1) / 2 := by
        simpa only [Nat.add_assoc] using
          Nat.div_le_div_right (Nat.mul_le_mul ha (Nat.add_le_add_right ha 1)) (c := 2)
      have htri := triangle_succ b
      rw [List.sum_cons]
      omega

/-- Existence of a strict partition of `k` into positive parts `≤ m` when `k ≤ m * (m + 1) / 2`. -/
theorem exists_strict_partition_of_le_triangle :
    ∀ (m k : ℕ), k ≤ m * (m + 1) / 2 →
      ∃ l : List ℕ, l.Pairwise (· > ·) ∧ (∀ x ∈ l, 0 < x) ∧ (∀ x ∈ l, x ≤ m) ∧ l.sum = k
  | 0, k, hk => ⟨[], .nil, by simp, by simp, by simp_all⟩
  | m + 1, k, hk => by
    have htri := triangle_succ m
    by_cases hle : k ≤ m * (m + 1) / 2
    · obtain ⟨l, hl, hpos, hlm, hsum⟩ := exists_strict_partition_of_le_triangle m k hle
      exact ⟨l, hl, hpos, fun x hx ↦ (hlm x hx).trans (Nat.le_succ m), hsum⟩
    · have hk2 : k ≤ (m + 1) * (m + 2) / 2 := by simpa only [Nat.add_assoc] using hk
      have hquad : 2 * m ≤ m * (m + 1) := by
        cases m with
        | zero => simp
        | succ _ => nlinarith
      obtain ⟨tl, htl, hpos, hlm, hsum⟩ :=
        exists_strict_partition_of_le_triangle m (k - (m + 1)) (by omega)
      refine ⟨(m + 1) :: tl, List.pairwise_cons.mpr ⟨fun x hx ↦ (hlm x hx).trans_lt
        (Nat.lt_succ_self m), htl⟩, ?_, ?_, by rw [List.sum_cons, hsum]; omega⟩
      · rintro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.succ_pos m
        · exact hpos x hx
      · rintro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (hlm x hx).trans (Nat.le_succ m)

/-- **Sharp distinct-part threshold equivalence**: for $g \ge 1$ and $k \in \mathbb{N}$, every
strict partition $l$ of $k$ into positive parts $\le g$ has positive last row weight
(equivalently $g \in l$) if and only if $g(g - 1)/2 + 1 \le k$. -/
theorem forall_last_doubledHookWeights_pos_iff {g : ℕ} (hg : 1 ≤ g) (k : ℕ) :
    (∀ (l : List ℕ) (hl : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x),
        (∀ x ∈ l, x ≤ g) → l.sum = k →
          1 ≤ doubledHookWeights g l hl hpos ⟨g - 1, Nat.sub_lt hg Nat.zero_lt_one⟩) ↔
      g * (g - 1) / 2 + 1 ≤ k := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hmul : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
  refine ⟨fun h ↦ ?_, fun hk l hl hpos hle hsum ↦ ?_⟩
  · -- Step 1: Below the triangular bound, construct a strict partition with parts `≤ m`.
    by_contra hlt
    simp only [Nat.add_sub_cancel] at hlt
    rw [hmul] at hlt
    obtain ⟨l, hl, hpos, hle, hsum⟩ := exists_strict_partition_of_le_triangle m k (by omega)
    have hle_g : ∀ x ∈ l, x ≤ m + 1 := fun x hx ↦ (hle x hx).trans (Nat.le_succ m)
    have hm1_mem := (last_doubledHookWeights_pos_iff hg hl hpos hle_g).mp
      (h l hl hpos hle_g hsum)
    have hm1_le := hle (m + 1) hm1_mem
    omega
  · -- Step 2: Above the triangular bound, `g = m + 1` is forced to appear as a part.
    rw [last_doubledHookWeights_pos_iff hg hl hpos hle]
    by_contra hnot
    have htri := sum_le_triangle_of_pairwise_gt hl (m := m) fun x hx ↦ by
      have hx_le := hle x hx
      have hx_ne : x ≠ m + 1 := fun hxg ↦ hnot (hxg ▸ hx)
      omega
    simp only [Nat.add_sub_cancel] at hk
    rw [hmul] at hk
    omega

end DoubledHook

section VerifiedExamples

private theorem verify_doubledHookWeights {g : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 0 < x) (w : Fin g → ℕ)
    (hmem : ∀ r : Fin g, (∀ c < w r, (r.val, c) ∈ doubledHookDiagram l hl hpos) ∧
      (r.val, w r) ∉ doubledHookDiagram l hl hpos) :
    doubledHookWeights g l hl hpos = w := by
  ext r
  rw [doubledHookWeights_apply, rowLen_eq_iff_forall_mem_notMem]
  exact hmem r

/-- Explicit Littlewood partition $2[(5, 3, 1)] = (6, 5, 4, 2, 1)$. -/
theorem doubledHookWeights_five_three_one :
    doubledHookWeights 5 [5, 3, 1] (by decide) (by decide) = ![6, 5, 4, 2, 1] := by
  refine verify_doubledHookWeights _ _ ![6, 5, 4, 2, 1] fun r ↦ ?_
  simp only [mem_doubledHookDiagram]
  fin_cases r <;> decide

/-- Explicit $g = 2$ Littlewood partition $2[(2)] = (3, 1)$. -/
theorem doubledHookWeights_g2 :
    doubledHookWeights 2 [2] (by decide) (by decide) = ![3, 1] := by
  refine verify_doubledHookWeights _ _ ![3, 1] fun r ↦ ?_
  simp only [mem_doubledHookDiagram]
  fin_cases r <;> decide

/-- Explicit $g = 3$ Littlewood partitions $2[(3, 1)]$, $2[(3, 2)]$, and $2[(3, 2, 1)]$. -/
theorem doubledHookWeights_g3 :
    doubledHookWeights 3 [3, 1] (by decide) (by decide) = ![4, 3, 1] ∧
      doubledHookWeights 3 [3, 2] (by decide) (by decide) = ![4, 4, 2] ∧
      doubledHookWeights 3 [3, 2, 1] (by decide) (by decide) = ![4, 4, 4] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine verify_doubledHookWeights _ _ _ fun r ↦ ?_
      simp only [mem_doubledHookDiagram]
      fin_cases r <;> decide

/-- Explicit $g = 4$ Littlewood partitions $2[(4, 2, 1)]$, $2[(4, 3)]$, $2[(4, 3, 1)]$,
$2[(4, 3, 2)]$, and $2[(4, 3, 2, 1)]$. -/
theorem doubledHookWeights_g4 :
    doubledHookWeights 4 [4, 2, 1] (by decide) (by decide) = ![5, 4, 4, 1] ∧
      doubledHookWeights 4 [4, 3] (by decide) (by decide) = ![5, 5, 2, 2] ∧
      doubledHookWeights 4 [4, 3, 1] (by decide) (by decide) = ![5, 5, 4, 2] ∧
      doubledHookWeights 4 [4, 3, 2] (by decide) (by decide) = ![5, 5, 5, 3] ∧
      doubledHookWeights 4 [4, 3, 2, 1] (by decide) (by decide) = ![5, 5, 5, 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · refine verify_doubledHookWeights _ _ _ fun r ↦ ?_
      simp only [mem_doubledHookDiagram]
      fin_cases r <;> decide

end VerifiedExamples

end YoungDiagram

end PaperLib
