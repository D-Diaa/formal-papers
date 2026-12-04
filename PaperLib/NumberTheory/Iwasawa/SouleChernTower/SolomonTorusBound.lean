/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoPigeonhole
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSylowDetect
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth

/-!
# Universal Maximal-Torus Detection and Solomon–Quillen `GL_N(𝔽_q)` Dimension Bounds

Combines `SolomonPartitionBound`, `TorusWeylKunneth`, `GlTwoPigeonhole`, `TorusSylowDetect`, and
`ProductKunnethDetect` to establish the full Quillen (1972) mod-`ℓ` cohomology upper bounds for
`GL_N(𝔽_q)` under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Universal Mod-`2` Maximal-Torus Detection (`map_diagonalTorusHom_injective_mod_two`)**:
   * For every odd finite field `Fq` (covering both `q ≡ 1 mod 4` and `q ≡ 3 mod 4`), every rank
     `N`, and every degree `d`, given mod-`2` classes `y ∈ H^3(GL_2(Fq))` and `z ∈ H^4(GL_2(Fq))`
     restricting to `u₀ t₁ + u₁ t₀` and `t₀ t₁`, restriction along `diagonalTorusHom Fq N` is
     injective on `H^d(GL_N(Fq); ZMod 2)`.
2. **Iterated Torus-Block Künneth Naturality and Mod-`2` Vandermonde Divisibility**:
   * Naturality of `torusProdKunnethEquiv` for `(Fin M → C) × H` and compatibility with
     `torusKunnethEquiv (M + 2)` on `(Fin M → Fqˣ) × GL_2(Fq) ↪ GL_{M+2}(Fq)`.
   * Combined with `GlTwoPigeonhole.gl2_mod_two_pigeonhole` and Weyl `S_N`-invariance, yields
     `(X a - X b) ∣ polyOf (firstKFinset N k) v` for all `a < b < k ≤ N` in characteristic `2`.
3. **Master `GL_N(𝔽_q)` Mod-`ℓ` Dimension Bounds (`adamsFiberBetti d`)**:
   * `finrank_groupCohomology_gl_le_adamsFiberBetti_odd`: **unconditional**
     `Module.finrank (ZMod ℓ) H^d(GL_N(Fq); ZMod ℓ) ≤ adamsFiberBetti d` for every odd prime
     `ℓ ∣ |Fq| - 1`, every `N`, and every `d`.
   * `finrank_groupCohomology_gl_le_adamsFiberBetti_two`:
     `Module.finrank (ZMod 2) H^d(GL_N(Fq); ZMod 2) ≤ adamsFiberBetti d` for every odd `Fq`,
     every `N`, and every `d`, given the degree-`3, 4` `GL_2(Fq)` classes `(he2, hc2)`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
* L. Solomon, *Invariants of finite reflection groups*, Nagoya Math. J. **22** (1963), 57–64.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Module Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoPigeonhole
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSylowDetect
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonTorusBound

/-! ### 1. Universal Mod-`2` Maximal-Torus Detection -/

section ModTwoTorusDetection

private lemma map_of_comp_injective' {k G₁ G₂ G₃ : Type} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (f : G₂ →* G₃) (g : G₁ →* G₂) (d : ℕ)
    (h : Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k)
        (f.comp g) (𝟙 _) d)) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d) := by
  have hcomp := groupCohomology.map_comp f g
    (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) (C := Rep.trivial k G₁ k)
    (𝟙 _) (𝟙 _) d
  have hcg : groupCohomology.map
      (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k) (f.comp g) (𝟙 _) d =
      groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d ≫
      groupCohomology.map (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k) g (𝟙 _) d := by
    rw [← hcomp]
    exact groupCohomology.map_congr rfl rfl d
  rw [hcg] at h
  exact Function.Injective.of_comp h

/-- **Universal Mod-`2` Maximal-Torus Detection for `GL_N(𝔽_q)` (All Odd `q`)**:
for every odd finite field `Fq` (covering both `q ≡ 1 mod 4` and `q ≡ 3 mod 4`), every rank `N`,
and every degree `d`, given `GL_2(Fq)` mod-`2` classes `y ∈ H^3` and `z ∈ H^4` restricting to
`u₀ t₁ + u₁ t₀` and `t₀ t₁`, restriction along `diagonalTorusHom Fq N` is injective on
`H^d(GL_N(Fq); ZMod 2)` (`\label{thm:sct-stb-mod2-torus}`). -/
theorem map_diagonalTorusHom_injective_mod_two {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (he2 : ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (hc2 : ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (N d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin N → Fqˣ) (ZMod 2))
        (diagonalTorusHom Fq N) (𝟙 _) d) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : Fintype.card Fq % 4 = 1 ∨ Fintype.card Fq % 4 = 3 := by
    obtain ⟨m, hm⟩ := hodd; omega
  rcases hmod with hq1 | hq3
  · have hdvd2 : 2 ∣ Fintype.card Fq - 1 := by
      obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
    exact map_diagonalTorusHom_injective_of_dvd_sub_one Nat.prime_two hdvd2 (Or.inr hq1) N d
  · have hblk := map_gl2BlockHom_injective_mod_two hq3 N d
    have hgl2 : ∀ k : ℕ, Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
          (diagonalTorusHom Fq 2) (𝟙 _) k) :=
      fun k ↦ (gl2_mod_two_pigeonhole hodd g hg hcard2 he2 hc2 k).1
    have hpi := groupCohomology_map_piMap_injective (k := ZMod 2) (diagonalTorusHom Fq 2)
      hgl2 (N / 2)
    have hid : ∀ k : ℕ, Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (Fin (N % 2) → Fqˣ) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin (N % 2) → Fqˣ) (ZMod 2))
          (MonoidHom.id (Fin (N % 2) → Fqˣ)) (𝟙 _) k) :=
      fun k ↦ map_mulEquiv_injective (MulEquiv.refl (Fin (N % 2) → Fqˣ)) k
    have hprod := groupCohomology_map_prodMap_injective (k := ZMod 2)
      (piMapMonoidHom fun _ : Fin (N / 2) ↦ diagonalTorusHom Fq 2)
      (MonoidHom.id (Fin (N % 2) → Fqˣ)) hpi hid d
    have hLHS := map_comp_injective (gl2BlockHom Fq N) _ d hblk hprod
    obtain ⟨eT, heT⟩ := gl2BlockHom_diagonalTorus_equiv Fq N
    have hcg := groupCohomology.map_congr
      (A := Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2)
        ((Fin (N / 2) → (Fin 2 → Fqˣ)) × (Fin (N % 2) → Fqˣ)) (ZMod 2))
      (φ := 𝟙 _) (ψ := 𝟙 _) heT rfl d
    rw [hcg] at hLHS
    exact map_of_comp_injective' (diagonalTorusHom Fq N) eT.toMonoidHom d hLHS

end ModTwoTorusDetection

/-! ### 2. Iterated Torus-Product Künneth Naturality and Mod-`2` Slice Divisibility -/

section TorusProdKunneth

/-- Degree tuples of length `M` with total degree at most `d`. -/
private abbrev SubDegTuple (M d : ℕ) : Type :=
  { e : Fin M → ℕ // ∑ i : Fin M, e i ≤ d }

private local instance instFintypeSubDegTuple (M d : ℕ) : Fintype (SubDegTuple M d) :=
  Fintype.ofEquiv { e : Fin M → Fin (d + 1) // ∑ i : Fin M, (e i).val ≤ d }
    { toFun := fun e ↦ ⟨fun i ↦ (e.1 i).val, e.2⟩
      invFun := fun e ↦
        ⟨fun i ↦ ⟨e.1 i, by
          have h := Finset.single_le_sum (f := e.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h2 := e.2; omega⟩, e.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

private def subDegTupleSplitEquiv (M d : ℕ) :
    (Σ p : Fin (d + 1), SubDegTuple M (d - p.val)) ≃ SubDegTuple (M + 1) d where
  toFun pe := ⟨Fin.cons pe.1.val pe.2.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have h1 := pe.2.2; have h2 := pe.1.isLt; omega⟩
  invFun e :=
    ⟨⟨e.1 0, by
      have h := Finset.single_le_sum (f := e.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      have h2 := e.2; omega⟩,
     ⟨fun i ↦ e.1 i.succ, by
      have h := e.2; rw [Fin.sum_univ_succ] at h; dsimp only; omega⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl)))
  right_inv e := Subtype.ext <| funext fun i ↦ by cases i using Fin.cases <;> rfl

private def torusProdSplitEquiv (C H : Type) [Group C] [Group H] (M : ℕ) :
    ((Fin (M + 1) → C) × H) ≃* C × ((Fin M → C) × H) where
  toFun p := (p.1 0, (fun i ↦ p.1 i.succ, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by cases i using Fin.cases <;> rfl) rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  map_mul' _ _ := rfl

private def torusZeroProdEquiv (C H : Type) [Group C] [Group H] :
    ((Fin 0 → C) × H) ≃* H where
  toFun p := p.2
  invFun h := (Fin.elim0, h)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Iterated algebraic Künneth isomorphism for `(Fin M → C) × H` with `(Nat.card C : k) = 0`. -/
private def torusProdKunnethEquiv (k : Type) [CommRing k] {C H : Type} [CommGroup C] [Fintype C]
    [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0) :
    ∀ (M d : ℕ),
      (∀ e : SubDegTuple M d, groupCohomology (Rep.trivial k H k) (d - ∑ i, e.1 i)) ≃ₗ[k]
        groupCohomology (Rep.trivial k ((Fin M → C) × H) k) d
  | 0, d =>
    let e0 : (∀ e : SubDegTuple 0 d, groupCohomology (Rep.trivial k H k) (d - ∑ i, e.1 i)) ≃ₗ[k]
        groupCohomology (Rep.trivial k H k) d :=
      { toFun := fun f ↦ f ⟨Fin.elim0, by simp⟩
        invFun := fun x e ↦ cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type))
          (by simp)) x
        left_inv := fun f ↦ funext fun e ↦ by
          have he : e = ⟨Fin.elim0, by simp⟩ := Subtype.ext (funext fun i ↦ Fin.elim0 i)
          subst he; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let iso0 := groupCohomology.mapIso
      (A := Rep.trivial k H k) (B := Rep.trivial k ((Fin 0 → C) × H) k)
      (torusZeroProdEquiv C H) (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    e0.trans iso0.symm.toLinearEquiv
  | M + 1, d =>
    let eSplit := torusProdSplitEquiv C H M
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × ((Fin M → C) × H)) k)
      (B := Rep.trivial k ((Fin (M + 1) → C) × H) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    let eDom : (∀ e : SubDegTuple (M + 1) d,
          groupCohomology (Rep.trivial k H k) (d - ∑ i, e.1 i)) ≃ₗ[k]
        (∀ p : Fin (d + 1), ∀ e' : SubDegTuple M (d - p.val),
          groupCohomology (Rep.trivial k H k) ((d - p.val) - ∑ i, e'.1 i)) :=
      { toFun := fun f p e' ↦
          cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) (by
            have h1 := e'.2; have h2 := p.isLt
            simp only [subDegTupleSplitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            omega)) (f (subDegTupleSplitEquiv M d ⟨p, e'⟩))
        invFun := fun f e ↦
          let pe := (subDegTupleSplitEquiv M d).symm e
          cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) (by
            have h1 := pe.2.2; have h2 := pe.1.isLt
            change (d - e.1 0) - ∑ i : Fin M, e.1 i.succ = d - ∑ i : Fin (M + 1), e.1 i
            rw [Fin.sum_univ_succ]; omega)) (f pe.1 pe.2)
        left_inv := fun f ↦ funext fun e ↦ by
          set pe := (subDegTupleSplitEquiv M d).symm e
          have he : subDegTupleSplitEquiv M d pe = e :=
            (subDegTupleSplitEquiv M d).apply_symm_apply e
          dsimp only
          refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
          rw [he]
        right_inv := fun f ↦ funext fun p ↦ funext fun e' ↦ by
          dsimp only
          have hpe : (subDegTupleSplitEquiv M d).symm (subDegTupleSplitEquiv M d ⟨p, e'⟩) =
              ⟨p, e'⟩ := (subDegTupleSplitEquiv M d).symm_apply_apply ⟨p, e'⟩
          refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
          rw [hpe]
        map_add' := fun f₁ f₂ ↦ funext fun p ↦ funext fun e' ↦ by
          have hadd : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
              (x y : groupCohomology (Rep.trivial k H k) n₁),
              cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) h) (x + y) =
                cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) h) x +
                cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) h) y := by
            rintro _ _ rfl _ _; rfl
          have heq : d - ∑ i, (subDegTupleSplitEquiv M d ⟨p, e'⟩).1 i =
              (d - p.val) - ∑ i, e'.1 i := by
            have h1 := e'.2; have h2 := p.isLt
            simp only [subDegTupleSplitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            omega
          exact hadd heq (f₁ _) (f₂ _)
        map_smul' := fun r f ↦ funext fun p ↦ funext fun e' ↦ by
          have hsmul : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
              (x : groupCohomology (Rep.trivial k H k) n₁),
              cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) h) (r • x) =
                r • cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) h) x :=
            by rintro _ _ rfl _; rfl
          have heq : d - ∑ i, (subDegTupleSplitEquiv M d ⟨p, e'⟩).1 i =
              (d - p.val) - ∑ i, e'.1 i := by
            have h1 := e'.2; have h2 := p.isLt
            simp only [subDegTupleSplitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            omega
          exact hsmul heq (f _) }
    let eIH : (∀ p : Fin (d + 1), ∀ e' : SubDegTuple M (d - p.val),
          groupCohomology (Rep.trivial k H k) ((d - p.val) - ∑ i, e'.1 i)) ≃ₗ[k]
        (∀ p : Fin (d + 1),
          groupCohomology (Rep.trivial k ((Fin M → C) × H) k) (d - p.val)) :=
      LinearEquiv.piCongrRight fun p ↦ torusProdKunnethEquiv k g hg hcard M (d - p.val)
    (eDom.trans (eIH.trans (cyclicProdKunnethEquiv k g hg ((Fin M → C) × H) hcard d))).trans
      isoSplit.symm.toLinearEquiv

private lemma directSum_of_trivialCup_eq {k G : Type} [CommRing k] [Group G]
    {p q d : ℕ} (h : p + q = d) (x : groupCohomology (Rep.trivial k G k) p)
    (y : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) d
      (trivialCup k G p q d h x y) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) (p + q)
      (trivialCup k G p q (p + q) rfl x y) := by
  subst h; rfl

private lemma of_torusProdKunnethEquiv (k : Type) [CommRing k] {C H : Type} [CommGroup C]
    [Fintype C] [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card C : k) = 0) :
    ∀ (M d : ℕ)
      (β : ∀ e : SubDegTuple M d, groupCohomology (Rep.trivial k H k) (d - ∑ i, e.1 i)),
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k ((Fin M → C) × H) k) m : Type)) d
        (torusProdKunnethEquiv k g hg hcard M d β) =
      ∑ e : SubDegTuple M d,
        cohomologyRingMap (k := k) (MonoidHom.fst (Fin M → C) H)
          (torusOrderedClass k g hg hcard M e.1) *
        cohomologyRingMap (k := k) (MonoidHom.snd (Fin M → C) H)
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k H k) m : Type))
            (d - ∑ i, e.1 i) (β e)) := by
  intro M
  induction M with
  | zero =>
    intro d β
    let e0 : SubDegTuple 0 d := ⟨Fin.elim0, by simp⟩
    have huniv : (Finset.univ : Finset (SubDegTuple 0 d)) = {e0} := by
      ext e; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (funext fun i ↦ Fin.elim0 i)
    rw [huniv, Finset.sum_singleton]
    have hord : torusOrderedClass k g hg hcard 0 e0.1 = 1 :=
      torusOrderedClass_zero k g hg hcard e0.1
    rw [hord, map_one, one_mul]
    let F0 := fun m ↦ (groupCohomology (Rep.trivial k ((Fin 0 → C) × H) k) m : Type)
    have hiso : (groupCohomology.mapIso (A := Rep.trivial k H k)
        (B := Rep.trivial k ((Fin 0 → C) × H) k)
        (torusZeroProdEquiv C H) (LinearEquiv.refl k k) (fun _ ↦ rfl) d).inv =
      groupCohomology.map (MonoidHom.snd (Fin 0 → C) H)
        (𝟙 (Rep.trivial k ((Fin 0 → C) × H) k)) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    change DirectSum.of F0 d ((groupCohomology.mapIso (A := Rep.trivial k H k)
      (B := Rep.trivial k ((Fin 0 → C) × H) k)
      (torusZeroProdEquiv C H) (LinearEquiv.refl k k) (fun _ ↦ rfl) d).inv (β e0)) = _
    rw [hiso]
    exact (cohomologyRingMap_of (MonoidHom.snd (Fin 0 → C) H) d (β e0)).symm
  | succ M ih =>
    intro d β
    let eSplit := torusProdSplitEquiv C H M
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × ((Fin M → C) × H)) k)
      (B := Rep.trivial k ((Fin (M + 1) → C) × H) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    have hiso : isoSplit.inv =
        groupCohomology.map eSplit.toMonoidHom
          (𝟙 (Rep.trivial k ((Fin (M + 1) → C) × H) k)) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    have hβ_cast (p : Fin (d + 1)) (e' : SubDegTuple M (d - p.val)) :
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k H k) m : Type))
          ((d - p.val) - ∑ i, e'.1 i)
          (cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k H k) n : Type)) (by
            have h1 := e'.2; have h2 := p.isLt
            simp only [subDegTupleSplitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            omega)) (β (subDegTupleSplitEquiv M d ⟨p, e'⟩))) =
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k H k) m : Type))
          (d - ∑ i, (subDegTupleSplitEquiv M d ⟨p, e'⟩).1 i)
          (β (subDegTupleSplitEquiv M d ⟨p, e'⟩)) := by
      refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext ?_ ?_)
      · have h1 := e'.2; have h2 := p.isLt
        simp only [subDegTupleSplitEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        omega
      · dsimp only; exact cast_heq _ _
    let FAll := fun m ↦ (groupCohomology (Rep.trivial k ((Fin (M + 1) → C) × H) k) m : Type)
    change DirectSum.of FAll d
      (isoSplit.inv (cyclicProdKunnethEquiv k g hg ((Fin M → C) × H) hcard d
        (fun p ↦ torusProdKunnethEquiv k g hg hcard M (d - p.val) _))) = _
    rw [hiso, ← cohomologyRingMap_of, cyclicProdKunnethEquiv_apply, map_sum, map_sum]
    rw [← Equiv.sum_comp (subDegTupleSplitEquiv M d), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [directSum_of_trivialCup_eq (by omega)]
    have hres1 : resTrivialSelf k (MonoidHom.fst C ((Fin M → C) × H)) =
        𝟙 (Rep.trivial k (C × ((Fin M → C) × H)) k) :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
    have hres2 : resTrivialSelf k (MonoidHom.snd C ((Fin M → C) × H)) =
        𝟙 (Rep.trivial k (C × ((Fin M → C) × H)) k) :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
    rw [hres1, hres2]
    let FM := fun m ↦ (groupCohomology (Rep.trivial k (C × ((Fin M → C) × H)) k) m : Type)
    have hcup_mul : ∀ (x : FM p.val) (y : FM (d - p.val)),
        DirectSum.of FM (p.val + (d - p.val))
          (trivialCup k (C × ((Fin M → C) × H)) p.val (d - p.val) (p.val + (d - p.val)) rfl x y) =
        DirectSum.of FM p.val x * DirectSum.of FM (d - p.val) y :=
      fun x y ↦ (DirectSum.of_mul_of x y).symm
    rw [hcup_mul, ← cohomologyRingMap_of, ← cohomologyRingMap_of, ih (d - p.val), map_sum,
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hβ_cast p e', map_mul, map_mul, map_mul, ← mul_assoc]
    have h1 : cohomologyRingMap (k := k) eSplit.toMonoidHom
        (cohomologyRingMap (k := k) (MonoidHom.fst C ((Fin M → C) × H))
          (DirectSum.of _ p.val (cyclicGen k g hg hcard p.val))) =
        cohomologyRingMap (k := k) (MonoidHom.fst (Fin (M + 1) → C) H)
          (cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin (M + 1)))
            (DirectSum.of _ p.val (cyclicGen k g hg hcard p.val))) := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp]
      rfl
    have h2 : cohomologyRingMap (k := k) eSplit.toMonoidHom
        (cohomologyRingMap (k := k) (MonoidHom.snd C ((Fin M → C) × H))
          (cohomologyRingMap (k := k) (MonoidHom.fst (Fin M → C) H)
            (torusOrderedClass k g hg hcard M e'.1))) =
        cohomologyRingMap (k := k) (MonoidHom.fst (Fin (M + 1) → C) H)
          (((List.finRange M).map fun i ↦
            cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) i.succ)
              (DirectSum.of _ (e'.1 i) (cyclicGen k g hg hcard (e'.1 i)))).prod) := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp, torusOrderedClass_eq_prod, map_list_prod, map_list_prod,
        List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply]
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp]
      rfl
    have h3 : cohomologyRingMap (k := k) eSplit.toMonoidHom
        (cohomologyRingMap (k := k) (MonoidHom.snd C ((Fin M → C) × H))
          (cohomologyRingMap (k := k) (MonoidHom.snd (Fin M → C) H)
            (DirectSum.of _ (d - ∑ i, (subDegTupleSplitEquiv M d ⟨p, e'⟩).1 i)
              (β (subDegTupleSplitEquiv M d ⟨p, e'⟩))))) =
        cohomologyRingMap (k := k) (MonoidHom.snd (Fin (M + 1) → C) H)
          (DirectSum.of _ (d - ∑ i, (subDegTupleSplitEquiv M d ⟨p, e'⟩).1 i)
            (β (subDegTupleSplitEquiv M d ⟨p, e'⟩))) := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp]
      rfl
    rw [h1, h2, h3, ← map_mul]
    congr 2
    simp only [torusOrderedClass_eq_prod, subDegTupleSplitEquiv, Equiv.coe_fn_mk,
      List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    congr 2

private lemma torusProdKunnethEquiv_natural (k : Type) [CommRing k] {C H₁ H₂ : Type}
    [CommGroup C] [Fintype C] [Group H₁] [Group H₂]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (φ : H₁ →* H₂) (M d : ℕ)
    (β : ∀ e : SubDegTuple M d, groupCohomology (Rep.trivial k H₂ k) (d - ∑ i, e.1 i)) :
    groupCohomology.map ((MonoidHom.id (Fin M → C)).prodMap φ)
        (𝟙 (Rep.trivial k ((Fin M → C) × H₁) k)) d
        (torusProdKunnethEquiv k g hg hcard M d β) =
      torusProdKunnethEquiv k g hg hcard M d
        (fun e ↦ groupCohomology.map φ (𝟙 (Rep.trivial k H₁ k)) (d - ∑ i, e.1 i) (β e)) := by
  apply DirectSum.of_injective d
  rw [← cohomologyRingMap_of, of_torusProdKunnethEquiv, of_torusProdKunnethEquiv, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_mul]
  have h1 : cohomologyRingMap (k := k) ((MonoidHom.id (Fin M → C)).prodMap φ)
      (cohomologyRingMap (k := k) (MonoidHom.fst (Fin M → C) H₂)
        (torusOrderedClass k g hg hcard M e.1)) =
      cohomologyRingMap (k := k) (MonoidHom.fst (Fin M → C) H₁)
        (torusOrderedClass k g hg hcard M e.1) := by
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]; rfl
  have h2 : cohomologyRingMap (k := k) ((MonoidHom.id (Fin M → C)).prodMap φ)
      (cohomologyRingMap (k := k) (MonoidHom.snd (Fin M → C) H₂)
        (DirectSum.of _ (d - ∑ i, e.1 i) (β e))) =
      cohomologyRingMap (k := k) (MonoidHom.snd (Fin M → C) H₁)
        (DirectSum.of _ (d - ∑ i, e.1 i)
          (groupCohomology.map φ (𝟙 (Rep.trivial k H₁ k)) (d - ∑ i, e.1 i) (β e))) := by
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← cohomologyRingMap_of,
      ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    rfl
  rw [h1, h2]

private def torusTailSplitEquiv (C : Type) [Group C] (M : ℕ) :
    (Fin (M + 2) → C) ≃* (Fin M → C) × (Fin 2 → C) where
  toFun u := (fun i ↦ u (Fin.castAdd 2 i), fun j ↦ u (Fin.natAdd M j))
  invFun p x := match finSumFinEquiv.symm x with
    | Sum.inl i => p.1 i
    | Sum.inr j => p.2 j
  left_inv u := funext fun x ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i => simp [finSumFinEquiv_apply_left]
    | inr j => simp [finSumFinEquiv_apply_right]
  right_inv := fun ⟨u, v⟩ ↦ Prod.ext
    (funext fun i ↦ by
      have : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
      simp [this])
    (funext fun j ↦ by
      have : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j :=
        finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_right j).symm
      simp [this])
  map_mul' _ _ := rfl

private def degTupleTailEquiv (M d : ℕ) :
    (Σ eL : SubDegTuple M d, DegTuple 2 (d - ∑ i, eL.1 i)) ≃ DegTuple (M + 2) d where
  toFun p := ⟨fun x ↦ match finSumFinEquiv.symm x with
      | Sum.inl i => p.1.1 i
      | Sum.inr j => p.2.1 j, by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    have h1 := p.1.2; have h2 := p.2.2; omega⟩
  invFun e :=
    ⟨⟨fun i ↦ e.1 (Fin.castAdd 2 i), by
      have h := e.2
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at h
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
      have hsum : (∑ i : Fin M, (fun i ↦ e.1 (Fin.castAdd 2 i)) i) =
          ∑ a₁ : Fin M, e.1 (Fin.castAdd 2 a₁) := rfl
      omega⟩,
     ⟨fun j ↦ e.1 (Fin.natAdd M j), by
      have h := e.2
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at h
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
      dsimp only
      omega⟩⟩
  left_inv := fun ⟨eL, eR⟩ ↦ by
    have hL : (⟨fun i ↦ match finSumFinEquiv.symm (Fin.castAdd 2 i) with
          | Sum.inl i' => eL.1 i'
          | Sum.inr j' => eR.1 j', by
        have h_eq : (∑ i : Fin M, match finSumFinEquiv.symm (Fin.castAdd 2 i) with
            | Sum.inl i' => eL.1 i' | Sum.inr j' => eR.1 j') = ∑ i : Fin M, eL.1 i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
              finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
            simp [this]
        exact h_eq.le.trans eL.2⟩ : SubDegTuple M d) = eL := Subtype.ext <| funext fun i ↦ by
      have : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
      simp [this]
    have hR : ∀ (a b : SubDegTuple M d) (hab : a = b)
        (x : DegTuple 2 (d - ∑ i, a.1 i)) (y : DegTuple 2 (d - ∑ i, b.1 i)),
        (∀ j, x.1 j = y.1 j) → HEq x y := by
      rintro a _ rfl x y h; exact heq_of_eq (Subtype.ext (funext h))
    refine Sigma.ext hL (hR _ _ hL _ _ fun j ↦ ?_)
    have : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_right j).symm
    simp [this]
  right_inv e := Subtype.ext <| funext fun x ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma list_finRange_add (M K : ℕ) :
    List.finRange (M + K) =
      (List.finRange M).map (Fin.castAdd K) ++ (List.finRange K).map (Fin.natAdd M) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < M
    · rw [List.getElem_append_left (by simp; omega)]
      ext; simp
    · rw [List.getElem_append_right (by simp; omega)]
      ext; simp; omega

private lemma torusProdKunnethEquiv_tail_compat (k : Type) [CommRing k] {C : Type} [CommGroup C]
    [Fintype C] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (M d : ℕ)
    (β : ∀ eL : SubDegTuple M d,
      groupCohomology (Rep.trivial k (Fin 2 → C) k) (d - ∑ i, eL.1 i))
    (eL : SubDegTuple M d) (eR : DegTuple 2 (d - ∑ i, eL.1 i)) :
    (torusKunnethEquiv k g hg hcard (M + 2) d).symm
        (groupCohomology.map (torusTailSplitEquiv C M).toMonoidHom
          (𝟙 (Rep.trivial k (Fin (M + 2) → C) k)) d
          (torusProdKunnethEquiv k g hg hcard M d β))
        (degTupleTailEquiv M d ⟨eL, eR⟩) =
      (torusKunnethEquiv k g hg hcard 2 (d - ∑ i, eL.1 i)).symm (β eL) eR := by
  let v : DegTuple (M + 2) d → k := fun e ↦
    let p := (degTupleTailEquiv M d).symm e
    (torusKunnethEquiv k g hg hcard 2 (d - ∑ i, p.1.1 i)).symm (β p.1) p.2
  have hmain : groupCohomology.map (torusTailSplitEquiv C M).toMonoidHom
      (𝟙 (Rep.trivial k (Fin (M + 2) → C) k)) d
      (torusProdKunnethEquiv k g hg hcard M d β) =
      torusKunnethEquiv k g hg hcard (M + 2) d v := by
    apply DirectSum.of_injective d
    rw [← cohomologyRingMap_of, of_torusProdKunnethEquiv, of_torusKunnethEquiv, map_sum,
      ← Equiv.sum_comp (degTupleTailEquiv M d), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun eL' _ ↦ ?_
    have hβ' : β eL' = torusKunnethEquiv k g hg hcard 2 (d - ∑ i, eL'.1 i)
        ((torusKunnethEquiv k g hg hcard 2 (d - ∑ i, eL'.1 i)).symm (β eL')) :=
      ((torusKunnethEquiv k g hg hcard 2 (d - ∑ i, eL'.1 i)).apply_symm_apply _).symm
    conv_lhs => rw [hβ']
    rw [of_torusKunnethEquiv, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun eR' _ ↦ ?_
    rw [map_smul, mul_smul_comm, map_smul]
    have hv_eq : v (degTupleTailEquiv M d ⟨eL', eR'⟩) =
        (torusKunnethEquiv k g hg hcard 2 (d - ∑ i, eL'.1 i)).symm (β eL') eR' := by
      dsimp only [v]
      rw [(degTupleTailEquiv M d).symm_apply_apply]
    rw [hv_eq]
    congr 1
    rw [map_mul, torusOrderedClass_eq_prod, torusOrderedClass_eq_prod, torusOrderedClass_eq_prod,
      list_finRange_add M 2, List.map_append, List.prod_append]
    congr 1
    · rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply]
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp]
      have hdeg : (degTupleTailEquiv M d ⟨eL', eR'⟩).1 (Fin.castAdd 2 i) = eL'.1 i := by
        have : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
        simp [degTupleTailEquiv, this]
      rw [hdeg]; rfl
    · rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro j _
      simp only [Function.comp_apply]
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply,
        ← cohomologyRingMap_comp]
      have hdeg : (degTupleTailEquiv M d ⟨eL', eR'⟩).1 (Fin.natAdd M j) = eR'.1 j := by
        have : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_right j).symm
        simp [degTupleTailEquiv, this]
      rw [hdeg]; rfl
  rw [hmain, LinearEquiv.symm_apply_apply]
  dsimp only [v]
  rw [(degTupleTailEquiv M d).symm_apply_apply]

private lemma polyOf_dvd_lastTwo_mod_two {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (he2 : ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (hc2 : ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (M d : ℕ) (ξ : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin (M + 2)) Fq) (ZMod 2)) d)
    (J : Finset (Fin (M + 2)))
    (hM0 : Fin.natAdd M (0 : Fin 2) ∈ J) (hM1 : Fin.natAdd M (1 : Fin 2) ∈ J) :
    (MvPolynomial.X (Fin.natAdd M (0 : Fin 2)) - MvPolynomial.X (Fin.natAdd M (1 : Fin 2)) :
        MvPolynomial (Fin (M + 2)) (ZMod 2)) ∣
      polyOf J ((torusKunnethEquiv (ZMod 2) g hg hcard2 (M + 2) d).symm
        (groupCohomology.map (diagonalTorusHom Fq (M + 2))
          (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d ξ)) := by
  classical
  let φBlk : (Fin M → Fqˣ) × GL (Fin 2) Fq →* GL (Fin (M + 2)) Fq :=
    (blockDirectSumHom Fq M 2).comp
      ((diagonalTorusHom Fq M).prodMap (MonoidHom.id (GL (Fin 2) Fq)))
  have hcomp_hom : (φBlk.comp ((MonoidHom.id (Fin M → Fqˣ)).prodMap (diagonalTorusHom Fq 2))).comp
      (torusTailSplitEquiv Fqˣ M).toMonoidHom = diagonalTorusHom Fq (M + 2) := by
    apply MonoidHom.ext; intro u
    change blockDirectSumHom Fq M 2
      (diagonalTorusHom Fq M (fun i ↦ u (Fin.castAdd 2 i)),
        diagonalTorusHom Fq 2 (fun j ↦ u (Fin.natAdd M j))) = diagonalTorusHom Fq (M + 2) u
    rw [blockDirectSumHom_diagonalTorusHom]
    congr 1; funext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  let η : groupCohomology (Rep.trivial (ZMod 2) ((Fin M → Fqˣ) × GL (Fin 2) Fq) (ZMod 2)) d :=
    groupCohomology.map φBlk (𝟙 (Rep.trivial (ZMod 2) ((Fin M → Fqˣ) × GL (Fin 2) Fq) (ZMod 2))) d ξ
  let α : ∀ eL : SubDegTuple M d,
      groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) (d - ∑ i, eL.1 i) :=
    (torusProdKunnethEquiv (ZMod 2) g hg hcard2 M d).symm η
  let β : ∀ eL : SubDegTuple M d,
      groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) (d - ∑ i, eL.1 i) :=
    fun eL ↦ groupCohomology.map (diagonalTorusHom Fq 2)
      (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) (d - ∑ i, eL.1 i) (α eL)
  have hres_eq : groupCohomology.map (diagonalTorusHom Fq (M + 2))
        (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d ξ =
      groupCohomology.map (torusTailSplitEquiv Fqˣ M).toMonoidHom
        (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d
        (torusProdKunnethEquiv (ZMod 2) g hg hcard2 M d β) := by
    have hη_eq : η = torusProdKunnethEquiv (ZMod 2) g hg hcard2 M d α :=
      ((torusProdKunnethEquiv (ZMod 2) g hg hcard2 M d).apply_symm_apply η).symm
    apply DirectSum.of_injective d
    rw [← cohomologyRingMap_of, ← hcomp_hom, cohomologyRingMap_comp, cohomologyRingMap_comp,
      AlgHom.comp_apply, AlgHom.comp_apply, cohomologyRingMap_of]
    change cohomologyRingMap (k := ZMod 2) (torusTailSplitEquiv Fqˣ M).toMonoidHom
        (cohomologyRingMap (k := ZMod 2)
          ((MonoidHom.id (Fin M → Fqˣ)).prodMap (diagonalTorusHom Fq 2))
          (DirectSum.of _ d η)) = _
    rw [hη_eq, cohomologyRingMap_of, torusProdKunnethEquiv_natural, cohomologyRingMap_of]
  set v := (torusKunnethEquiv (ZMod 2) g hg hcard2 (M + 2) d).symm
    (groupCohomology.map (diagonalTorusHom Fq (M + 2))
      (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d ξ)
  have hv_coord : ∀ (eL : SubDegTuple M d) (eR : DegTuple 2 (d - ∑ i, eL.1 i)),
      v (degTupleTailEquiv M d ⟨eL, eR⟩) =
        (torusKunnethEquiv (ZMod 2) g hg hcard2 2 (d - ∑ i, eL.1 i)).symm (β eL) eR := by
    intro eL eR
    dsimp only [v]; rw [hres_eq]
    exact torusProdKunnethEquiv_tail_compat (ZMod 2) g hg hcard2 M d β eL eR
  let JL : Finset (Fin M) := Finset.univ.filter fun i ↦ Fin.castAdd 2 i ∈ J
  have hodd_iff : ∀ (eL : SubDegTuple M d) (eR : DegTuple 2 (d - ∑ i, eL.1 i)),
      oddSupp (degTupleTailEquiv M d ⟨eL, eR⟩) = J ↔
        (Finset.univ.filter fun i : Fin M ↦ Odd (eL.1 i)) = JL ∧
          oddSupp eR = Finset.univ := by
    intro eL eR
    constructor
    · intro hJ
      refine ⟨?_, ?_⟩
      · ext i
        simp only [JL, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hJ, mem_oddSupp]
        have : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
        simp [degTupleTailEquiv, this]
      · ext j
        simp only [mem_oddSupp, Finset.mem_univ, iff_true]
        have hj : Fin.natAdd M j ∈ J := by fin_cases j <;> assumption
        rw [← hJ, mem_oddSupp] at hj
        have : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_right j).symm
        simpa [degTupleTailEquiv, this] using hj
    · rintro ⟨hL, hR⟩
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        rw [finSumFinEquiv_apply_left]
        have hmem : i ∈ JL ↔ Fin.castAdd 2 i ∈ J := by simp [JL]
        rw [← hmem, ← hL, mem_oddSupp, Finset.mem_filter]
        have hsymm : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_left i).symm
        simp only [Finset.mem_univ, true_and, degTupleTailEquiv, Equiv.coe_fn_mk, hsymm]
      | inr j =>
        rw [finSumFinEquiv_apply_right]
        have hj : Fin.natAdd M j ∈ J := by fin_cases j <;> assumption
        have hjR : j ∈ oddSupp eR := by rw [hR]; exact Finset.mem_univ j
        rw [mem_oddSupp] at hjR ⊢
        have hsymm : finSumFinEquiv.symm (Fin.natAdd M j) = Sum.inr j :=
          finSumFinEquiv.symm_apply_eq.2 (finSumFinEquiv_apply_right j).symm
        simp only [degTupleTailEquiv, Equiv.coe_fn_mk, hsymm, hj, iff_true]
        exact hjR
  have hpoly_decomp : polyOf J v =
      ∑ eL ∈ Finset.univ.filter
          (fun eL : SubDegTuple M d ↦ (Finset.univ.filter fun i : Fin M ↦ Odd (eL.1 i)) = JL),
        MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun x : Fin (M + 2) ↦
              match finSumFinEquiv.symm x with
              | Sum.inl i => eL.1 i / 2
              | Sum.inr _ => 0) 1 *
          MvPolynomial.rename (Fin.natAdd M)
            (polyOf Finset.univ
              ((torusKunnethEquiv (ZMod 2) g hg hcard2 2 (d - ∑ i, eL.1 i)).symm (β eL))) := by
    rw [polyOf_eq_sum, Finset.sum_filter, ← Equiv.sum_comp (degTupleTailEquiv M d),
      Fintype.sum_sigma]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun eL _ ↦ ?_
    by_cases hL : (Finset.univ.filter fun i : Fin M ↦ Odd (eL.1 i)) = JL
    · rw [ite_eq_left hL, polyOf_eq_sum, map_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun eR _ ↦ ?_
      by_cases hR : oddSupp eR = Finset.univ
      · have hJ : oddSupp (degTupleTailEquiv M d ⟨eL, eR⟩) = J := (hodd_iff eL eR).2 ⟨hL, hR⟩
        rw [ite_eq_left hJ, ite_eq_left hR, hv_coord eL eR, MvPolynomial.rename_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        congr 2
        ext x
        rw [Finsupp.add_apply]
        change evenExp (degTupleTailEquiv M d ⟨eL, eR⟩) x =
          (match finSumFinEquiv.symm x with | Sum.inl i => eL.1 i / 2 | Sum.inr _ => 0) +
          Finsupp.mapDomain (Fin.natAdd M) (Finsupp.equivFunOnFinite.symm (evenExp eR)) x
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
        cases s with
        | inl i =>
          have hmap0 : Finsupp.mapDomain (Fin.natAdd M)
              (Finsupp.equivFunOnFinite.symm (evenExp eR)) (finSumFinEquiv (Sum.inl i)) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp [finSumFinEquiv_apply_left] at hv; omega
          rw [Equiv.symm_apply_apply, hmap0, add_zero]
          simp [degTupleTailEquiv]
        | inr j =>
          rw [Equiv.symm_apply_apply, zero_add, finSumFinEquiv_apply_right,
            Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective 2 M)]
          change evenExp (degTupleTailEquiv M d ⟨eL, eR⟩) (Fin.natAdd M j) = evenExp eR j
          simp [degTupleTailEquiv, finSumFinEquiv.symm_apply_eq.2
            (finSumFinEquiv_apply_right j).symm]
      · have hJ : oddSupp (degTupleTailEquiv M d ⟨eL, eR⟩) ≠ J :=
          fun h ↦ hR ((hodd_iff eL eR).1 h).2
        rw [ite_eq_right hJ, ite_eq_right hR]
    · rw [ite_eq_right hL]
      exact Finset.sum_eq_zero fun eR _ ↦
        ite_eq_right fun h ↦ hL ((hodd_iff eL eR).1 h).1
  rw [hpoly_decomp]
  refine Finset.dvd_sum fun eL _ ↦ dvd_mul_of_dvd_right ?_ _
  have hdvd2 := (gl2_mod_two_pigeonhole hodd g hg hcard2 he2 hc2 (d - ∑ i, eL.1 i)).2 (α eL)
  obtain ⟨Q, hQ⟩ := hdvd2
  refine ⟨MvPolynomial.rename (Fin.natAdd M) Q, ?_⟩
  have hrm := congrArg (MvPolynomial.rename (Fin.natAdd M)) hQ
  have hβ_eq : β eL = groupCohomology.map (diagonalTorusHom Fq 2)
      (𝟙 (res (diagonalTorusHom Fq 2) (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))))
      (d - ∑ i, eL.1 i) (α eL) := rfl
  rw [hβ_eq]
  simpa only [map_mul, map_sub, MvPolynomial.rename_X] using hrm

private lemma rename_polyOf_mod_two {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    {N d : ℕ} (v : DegTuple N d → ZMod 2)
    (hinv : ∀ w : Equiv.Perm (Fin N),
      groupCohomology.map (permTorusHom C N w) (𝟙 (Rep.trivial (ZMod 2) (Fin N → C) (ZMod 2))) d
        (torusKunnethEquiv (ZMod 2) g hg hcard2 N d v) =
      torusKunnethEquiv (ZMod 2) g hg hcard2 N d v)
    (I : Finset (Fin N)) (w : Equiv.Perm (Fin N)) :
    MvPolynomial.rename w (polyOf I v) = polyOf (I.image w) v := by
  classical
  simp only [polyOf_eq_sum, map_sum, MvPolynomial.rename_monomial]
  let ePerm : DegTuple N d ≃ DegTuple N d :=
    { toFun := fun f ↦ ⟨f.1 ∘ w.symm, (Equiv.sum_comp w.symm f.1).trans f.2⟩
      invFun := fun f ↦ ⟨f.1 ∘ w, (Equiv.sum_comp w f.1).trans f.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp) }
  have hsupp : ∀ f : DegTuple N d, oddSupp (ePerm f) = (oddSupp f).image w := fun f ↦ by
    ext j
    simp only [mem_oddSupp, Finset.mem_image]
    constructor
    · intro h; exact ⟨w.symm j, h, w.apply_symm_apply j⟩
    · rintro ⟨i, hi, rfl⟩; simpa [ePerm] using hi
  refine Finset.sum_nbij' (fun f ↦ ePerm f) (fun f ↦ ePerm.symm f) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, by rw [hsupp, hf.2]⟩
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hsupp (ePerm.symm f)
    rw [Equiv.apply_symm_apply, hf.2] at h1
    exact Finset.image_injective w.injective h1.symm
  · intro f _; exact ePerm.symm_apply_apply f
  · intro f _; exact ePerm.apply_symm_apply f
  · intro f _
    have hdom : Finsupp.mapDomain w (Finsupp.equivFunOnFinite.symm (evenExp f)) =
        Finsupp.equivFunOnFinite.symm (evenExp (ePerm f)) := by
      rw [← Finsupp.equivMapDomain_eq_mapDomain]
      ext j; rw [Finsupp.equivMapDomain_apply]; rfl
    have hv : v (ePerm f) = v f := by
      have hlaw := weyl_invariant_coord_law (ZMod 2) g hg hcard2 v w.symm (hinv w.symm) f
      have hneg1 : (-1 : ZMod 2) = 1 := rfl
      rw [hneg1, one_pow, one_smul] at hlaw
      exact hlaw
    rw [hdom, hv]

private lemma exists_perm_pair {N : ℕ} {x y a b : Fin N} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ w : Equiv.Perm (Fin N), w x = a ∧ w y = b := by
  let w₁ : Equiv.Perm (Fin N) := Equiv.swap x a
  let y' : Fin N := w₁ y
  have hy'a : y' ≠ a := fun h ↦ hxy (w₁.injective (by simp [w₁, y', h]))
  let w₂ : Equiv.Perm (Fin N) := Equiv.swap y' b
  refine ⟨w₁.trans w₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, w₁, Equiv.swap_apply_left, w₂]
    exact Equiv.swap_apply_of_ne_of_ne hy'a.symm hab
  · simp [w₂, y']

private lemma polyOf_firstK_dvd_mod_two {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (he2 : ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (hc2 : ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (N d : ℕ) (ξ : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2)) d)
    (k : ℕ) (a b : Fin N) (hab : a < b) (hbk : b.val < k) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) (ZMod 2)) ∣
      polyOf (firstKFinset N k)
        ((torusKunnethEquiv (ZMod 2) g hg hcard2 N d).symm
          (groupCohomology.map (diagonalTorusHom Fq N)
            (𝟙 (Rep.trivial (ZMod 2) (Fin N → Fqˣ) (ZMod 2))) d ξ)) := by
  have h2N : 2 ≤ N := by have := a.isLt; have := b.isLt; have : a.val < b.val := hab; omega
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 2 := ⟨N - 2, by omega⟩
  have hxy : Fin.natAdd M (0 : Fin 2) ≠ Fin.natAdd M (1 : Fin 2) := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  obtain ⟨w, hwa, hwb⟩ := exists_perm_pair hxy (ne_of_lt hab)
  let J : Finset (Fin (M + 2)) := (firstKFinset (M + 2) k).image w.symm
  have hM0 : Fin.natAdd M (0 : Fin 2) ∈ J := by
    refine Finset.mem_image.2 ⟨a, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by have : a.val < b.val := hab; omega⟩
    · rw [← hwa, Equiv.symm_apply_apply]
  have hM1 : Fin.natAdd M (1 : Fin 2) ∈ J := by
    refine Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbk⟩, ?_⟩
    rw [← hwb, Equiv.symm_apply_apply]
  have hdvdJ := polyOf_dvd_lastTwo_mod_two hodd g hg hcard2 he2 hc2 M d ξ J hM0 hM1
  set v := (torusKunnethEquiv (ZMod 2) g hg hcard2 (M + 2) d).symm
    (groupCohomology.map (diagonalTorusHom Fq (M + 2))
      (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d ξ)
  have hinv : ∀ σ : Equiv.Perm (Fin (M + 2)),
      groupCohomology.map (permTorusHom Fqˣ (M + 2) σ)
        (𝟙 (Rep.trivial (ZMod 2) (Fin (M + 2) → Fqˣ) (ZMod 2))) d
        (torusKunnethEquiv (ZMod 2) g hg hcard2 (M + 2) d v) =
      torusKunnethEquiv (ZMod 2) g hg hcard2 (M + 2) d v := fun σ ↦ by
    dsimp only [v]; rw [LinearEquiv.apply_symm_apply]
    have hweyl := groupCohomology_diagonalTorusHom_weyl_invariant (ZMod 2) Fq (ZMod 2) (M + 2) d σ
    exact ConcreteCategory.congr_hom hweyl ξ
  have hren := rename_polyOf_mod_two g hg hcard2 v hinv J w
  have hJim : J.image w = firstKFinset (M + 2) k := by
    dsimp only [J]
    rw [Finset.image_image]
    have hcomp : ((w : Fin (M + 2) → Fin (M + 2)) ∘ (w.symm : Fin (M + 2) → Fin (M + 2))) = id :=
      funext fun x ↦ w.apply_symm_apply x
    rw [hcomp, Finset.image_id]
  rw [hJim] at hren
  obtain ⟨Q, hQ⟩ := hdvdJ
  refine ⟨MvPolynomial.rename w Q, ?_⟩
  have hrm := congrArg (MvPolynomial.rename w) hQ
  rw [hren, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, hwa, hwb] at hrm
  exact hrm

end TorusProdKunneth

/-! ### 3. Master Solomon–Quillen `GL_N(𝔽_q)` Dimension Bounds -/

section MasterGlBounds

/-- **Unconditional Solomon–Quillen Dimension Bound for Odd Primes `ℓ ∣ |Fq| - 1`**:
for every finite field `Fq`, every odd prime `ℓ ∣ |Fq| - 1`, every rank `N`, and every degree `d`,
`Module.finrank (ZMod ℓ) H^d(GL_N(Fq); ZMod ℓ) ≤ adamsFiberBetti d`
(`\label{thm:sct-stb-odd}`). -/
theorem finrank_groupCohomology_gl_le_adamsFiberBetti_odd {Fq : Type} [Field Fq] [Fintype Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : ℓ ≠ 2) (hdvd : ℓ ∣ Fintype.card Fq - 1) (N d : ℕ) :
    Module.finrank (ZMod ℓ)
        (groupCohomology (Rep.trivial (ZMod ℓ) (GL (Fin N) Fq) (ZMod ℓ)) d) ≤
      adamsFiberBetti d := by
  classical
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hcard : (Nat.card Fqˣ : ZMod ℓ) = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    exact (ZMod.natCast_eq_zero_iff (Fintype.card Fq - 1) ℓ).2 hdvd
  let φ : groupCohomology (Rep.trivial (ZMod ℓ) (GL (Fin N) Fq) (ZMod ℓ)) d →ₗ[ZMod ℓ]
      (DegTuple N d → ZMod ℓ) :=
    (torusKunnethEquiv (ZMod ℓ) g hg hcard N d).symm.toLinearMap.comp
      (groupCohomology.map (diagonalTorusHom Fq N)
        (𝟙 (Rep.trivial (ZMod ℓ) (Fin N → Fqˣ) (ZMod ℓ))) d).hom
  have hφ_inj : Function.Injective φ :=
    (torusKunnethEquiv (ZMod ℓ) g hg hcard N d).symm.injective.comp
      (map_diagonalTorusHom_injective_of_dvd_sub_one hℓ hdvd (Or.inl hℓ_odd) N d)
  have hweyl_v : ∀ v ∈ LinearMap.range φ, ∀ w : Equiv.Perm (Fin N),
      groupCohomology.map (permTorusHom Fqˣ N w)
        (𝟙 (Rep.trivial (ZMod ℓ) (Fin N → Fqˣ) (ZMod ℓ))) d
        (torusKunnethEquiv (ZMod ℓ) g hg hcard N d v) =
      torusKunnethEquiv (ZMod ℓ) g hg hcard N d v := by
    rintro _ ⟨ξ, rfl⟩ w
    dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom
      (groupCohomology_diagonalTorusHom_weyl_invariant (ZMod ℓ) Fq (ZMod ℓ) N d w) ξ
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h2dvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 h0
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    have hge : 2 ≤ ℓ := hℓ.two_le
    exact hℓ_odd (le_antisymm hle hge)
  have hbound : Module.finrank (ZMod ℓ) (LinearMap.range φ) ≤ adamsFiberBetti d :=
    finrank_solomonSubspace_le_adamsFiberBetti (LinearMap.range φ)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod ℓ) g hg hcard v (hweyl_v v hv)).1)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod ℓ) g hg hcard v (hweyl_v v hv)).2.1)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod ℓ) g hg hcard v (hweyl_v v hv)).2.2)
      (fun v hv k a b hab hbk ↦
        dvd_X_sub_X_of_rename_swap_neg h2ne (ne_of_lt hab) (polyOf (firstKFinset N k) v)
          ((polyOf_weyl_properties (ZMod ℓ) g hg hcard v (hweyl_v v hv)).2.1 k a b hab hbk))
  rwa [LinearMap.finrank_range_of_inj hφ_inj] at hbound

/-- **Solomon–Quillen Mod-`2` Dimension Bound for `GL_N(𝔽_q)` (All Odd `q`)**:
for every odd finite field `Fq`, every rank `N`, and every degree `d`, given mod-`2` `GL_2(Fq)`
classes `(he2, hc2)`,
`Module.finrank (ZMod 2) H^d(GL_N(Fq); ZMod 2) ≤ adamsFiberBetti d`
(`\label{thm:sct-stb-two}`). -/
theorem finrank_groupCohomology_gl_le_adamsFiberBetti_two {Fq : Type} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (he2 : ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (hc2 : ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (N d : ℕ) :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2)) d) ≤
      adamsFiberBetti d := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2)) d →ₗ[ZMod 2]
      (DegTuple N d → ZMod 2) :=
    (torusKunnethEquiv (ZMod 2) g hg hcard2 N d).symm.toLinearMap.comp
      (groupCohomology.map (diagonalTorusHom Fq N)
        (𝟙 (Rep.trivial (ZMod 2) (Fin N → Fqˣ) (ZMod 2))) d).hom
  have hφ_inj : Function.Injective φ :=
    (torusKunnethEquiv (ZMod 2) g hg hcard2 N d).symm.injective.comp
      (map_diagonalTorusHom_injective_mod_two hodd g hg hcard2 he2 hc2 N d)
  have hweyl_v : ∀ v ∈ LinearMap.range φ, ∀ w : Equiv.Perm (Fin N),
      groupCohomology.map (permTorusHom Fqˣ N w)
        (𝟙 (Rep.trivial (ZMod 2) (Fin N → Fqˣ) (ZMod 2))) d
        (torusKunnethEquiv (ZMod 2) g hg hcard2 N d v) =
      torusKunnethEquiv (ZMod 2) g hg hcard2 N d v := by
    rintro _ ⟨ξ, rfl⟩ w
    dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom
      (groupCohomology_diagonalTorusHom_weyl_invariant (ZMod 2) Fq (ZMod 2) N d w) ξ
  have hbound : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ adamsFiberBetti d :=
    finrank_solomonSubspace_le_adamsFiberBetti (LinearMap.range φ)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod 2) g hg hcard2 v (hweyl_v v hv)).1)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod 2) g hg hcard2 v (hweyl_v v hv)).2.1)
      (fun v hv ↦ (polyOf_weyl_properties (ZMod 2) g hg hcard2 v (hweyl_v v hv)).2.2)
      (by
        rintro _ ⟨ξ, rfl⟩ k a b hab hbk
        exact polyOf_firstK_dvd_mod_two hodd g hg hcard2 he2 hc2 N d ξ k a b hab hbk)
  rwa [LinearMap.finrank_range_of_inj hφ_inj] at hbound

end MasterGlBounds

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `SolomonTorusBound`:
1. Unconditional mod-`3` bound on `GL_2(𝔽_7)` in degree `1`: `finrank ≤ adamsFiberBetti 1 = 1`;
2. Unconditional mod-`3` bound on `GL_3(𝔽_7)` in degree `3`: `finrank ≤ adamsFiberBetti 3 = 2`
   (`\label{prop:sct-stb-ground}`). -/
theorem ground_and_sharpness_solomonTorusBound :
    Module.finrank (ZMod 3)
        (groupCohomology (Rep.trivial (ZMod 3) (GL (Fin 2) (ZMod 7)) (ZMod 3)) 1) ≤ 1 ∧
      Module.finrank (ZMod 3)
        (groupCohomology (Rep.trivial (ZMod 3) (GL (Fin 3) (ZMod 7)) (ZMod 3)) 3) ≤ 2 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h37 : 3 ∣ Fintype.card (ZMod 7) - 1 := by rw [ZMod.card]; decide
  have h1 := finrank_groupCohomology_gl_le_adamsFiberBetti_odd
    (Fq := ZMod 7) Nat.prime_three (by decide) h37 2 1
  have h2 := finrank_groupCohomology_gl_le_adamsFiberBetti_odd
    (Fq := ZMod 7) Nat.prime_three (by decide) h37 3 3
  have hp2 : pEven 2 = 1 := by
    simpa using (pEven_two_mul 1).trans (by
      have huniq : Unique (Nat.Partition 1) :=
        { default := ⟨{1}, by simp, by simp⟩
          uniq := fun p ↦ Nat.Partition.ext <| by
            have hsum := p.parts_sum
            have hne : p.parts ≠ 0 := fun h0 ↦ by rw [h0] at hsum; simp at hsum
            obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
            obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
            have ha1 : 1 ≤ a := p.parts_pos ha
            rw [hs, Multiset.sum_cons] at hsum
            have ha_eq : a = 1 := by omega
            have hs0 : s.sum = 0 := by omega
            have hs_eq : s = 0 := Multiset.eq_zero_of_forall_notMem fun b hb ↦ by
              have hb1 : 1 ≤ b := p.parts_pos (by rw [hs]; exact Multiset.mem_cons_of_mem hb)
              have hle := Multiset.le_sum_of_mem hb
              omega
            rw [hs, ha_eq, hs_eq]; rfl }
      exact Fintype.card_unique)
  have hB1 : adamsFiberBetti 1 = 1 := by
    simp [adamsFiberBetti_eq_sum, Finset.sum_range_succ]
  have hB3 : adamsFiberBetti 3 = 2 := by
    have hp3 : pEven 3 = 0 := pEven_of_odd (by decide)
    simp [adamsFiberBetti_eq_sum, Finset.sum_range_succ, hp2, hp3]
  exact ⟨hB1 ▸ h1, hB3 ▸ h2⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonTorusBound
