/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.Determinant.Splitting
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UniversalGlChern

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Canonical Mod-`r^m` Chern Classes of `GL_N(𝔽_q)`

Building on `TorusWeyl`, `GlMonomialSylow`, `TorusWeylCohomology`, and `UniversalGlChern`,
this module establishes:
1. Multiplication additivity `mul^*(t_g) = pr₁^*(t_g) + pr₂^*(t_g)` in `H^2(C × C, k)` and the
   global first Chern class `glFirstChernClass = det^*(t_ζ)` for all ranks `N`.
2. Canonical mod-`r^m` Chern classes `glChernClass ζ i ∈ H^{2i}(GL_N(𝔽_q); ZMod (r^m))` for
   odd primes `r ≠ 2`, `1 ≤ m`, `r^m ∣ q - 1`, and `N < r`, restricting to `e_i(t_1, …, t_N)` on
   `T_N(𝔽_q)` and generating an injective polynomial subalgebra `(ZMod (r^m))[c_1, …, c_N]`.
3. Product torus detection injectivity, the **Whitney sum formula**, **stabilization**
   `GL_N(𝔽_q) ↪ GL_{N+1}(𝔽_q)`, **classifying-space** naturality on `BGL_N(𝔽_q)`,
   **field-extension naturality**, **Galois equivariance**, and **`m + 1 → m` modulus coherence**.
4. The **reduced Kronecker–Bott homomorphism** `reducedBottGL : GL_N(R) × GL_1(R) →* GL_{N+N}(R)`
   sending `(A, u) ↦ (A ⊗ u) ⊕ (I_N ⊗ u⁻¹)`, Whitehead elementary-subgroup closure
   `E_N(R) × GL_1(R) →* E_{N+N}(R)`, the exact reduced-Bott Chern polynomial expansion
   (`chernClass_reducedBott_eq`, `chernClass_reducedBott_of_sq_zero`), and the cohomological
   Cartan–Bott pullback law on tori (`torusChernClass_reducedBott`) and on `GL_N(𝔽_q)`
   (`glChernClass_reducedBott`).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology Matrix
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern

universe u

private theorem of_eq_iff {k G : Type u} [CommRing k] [Group G] {n : ℕ}
    {x y : groupCohomology (Rep.trivial k G k) n}
    (h : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n x =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n y) :
    x = y := by
  simpa only [DirectSum.of_eq_same] using congrArg (fun a : CohomologyRing k G ↦ a n) h

private theorem directSum_of_trivialCup_eq {k G : Type u} [CommRing k] [Group G]
    {a b c : ℕ} (h : a + b = c)
    (x : groupCohomology (Rep.trivial k G k) a)
    (y : groupCohomology (Rep.trivial k G k) b) :
    DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) (a + b)
        (trivialCup k G a b (a + b) rfl x y) =
      DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) c
        (trivialCup k G a b c h x y) := by
  subst h; rfl

private theorem of_trivialCup_eq_mul {k G : Type u} [CommRing k] [Group G]
    {a b c : ℕ} (h : a + b = c)
    (x : groupCohomology (Rep.trivial k G k) a)
    (y : groupCohomology (Rep.trivial k G k) b) :
    DirectSum.of (fun d ↦ (groupCohomology (Rep.trivial k G k) d : Type u)) c
        (trivialCup k G a b c h x y) =
      DirectSum.of (fun d ↦ (groupCohomology (Rep.trivial k G k) d : Type u)) a x *
        DirectSum.of (fun d ↦ (groupCohomology (Rep.trivial k G k) d : Type u)) b y := by
  rw [DirectSum.of_mul_of]
  exact (directSum_of_trivialCup_eq h x y).symm

private theorem map_comp_id_trivial {k G₁ G₂ G₃ : Type u} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₃) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₃ k) n) :
    groupCohomology.map φ₁ (𝟙 (Rep.trivial k G₁ k)) n
        (groupCohomology.map φ₂ (𝟙 (Rep.trivial k G₂ k)) n x) =
      groupCohomology.map (φ₂.comp φ₁) (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h := congrArg (fun a : CohomologyRing k G₁ ↦ a n)
    (congrArg (fun f ↦ f (DirectSum.of _ n x)) (cohomologyRingMap_comp (k := k) φ₂ φ₁).symm)
  simpa only [AlgHom.comp_apply, cohomologyRingMap_of, DirectSum.of_eq_same] using h

private theorem map_congr_id_trivial {k G₁ G₂ : Type u} [CommRing k]
    [Group G₁] [Group G₂] {φ ψ : G₁ →* G₂} (h : φ = ψ) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x =
      groupCohomology.map ψ (𝟙 (Rep.trivial k G₁ k)) n x := by
  subst h; rfl

private theorem map_resTrivialSelf_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialSelf k φ) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : resTrivialSelf k φ =
      (𝟙 (Rep.trivial k G₁ k) : Rep.res φ (Rep.trivial k G₂ k) ⟶ Rep.trivial k G₁ k) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  rw [h]

/-! ### 1. Determinant Additivity in `H^2` and Finite-Field `GL_N(𝔽_q)` Chern Classes -/

section FiniteFieldChern

theorem isUnit_zmod_pow_of_coprime {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    (k : ℕ) (hcop : Nat.Coprime r k) : IsUnit (k : ZMod (r ^ m)) := by
  have _ := hm
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  exact (ZMod.isUnit_iff_coprime k (r ^ m)).mpr (hcop.symm.pow_right m)

private theorem map_H2π_trivial' {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (z : cocycles₂ (Rep.trivial k G₂ k)) :
    groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) 2 (H2π (Rep.trivial k G₂ k) z) =
      H2π (Rep.trivial k G₁ k)
        ⟨fun p ↦ z (φ p.1, φ p.2), (mem_cocycles₂_iff _).mpr fun a b c ↦ by
          simpa only [Rep.trivial_ρ_apply, Representation.trivial_apply, map_mul] using
            (mem_cocycles₂_iff z).mp z.2 (φ a) (φ b) (φ c)⟩ := by
  let A₂ := Rep.trivial k G₂ k
  let A₁ := Rep.trivial k G₁ k
  let z₁ : cocycles₂ A₁ :=
    ⟨fun p ↦ z (φ p.1, φ p.2), (mem_cocycles₂_iff _).mpr fun a b c ↦ by
      simpa only [A₁, Rep.trivial_ρ_apply, Representation.trivial_apply, map_mul] using
        (mem_cocycles₂_iff z).mp z.2 (φ a) (φ b) (φ c)⟩
  change groupCohomology.map φ (𝟙 A₁) 2 (π A₂ 2 ((isoCocycles₂ A₂).inv z)) =
    π A₁ 2 ((isoCocycles₂ A₁).inv z₁)
  rw [π_map_apply φ (𝟙 A₁) 2 ((isoCocycles₂ A₂).inv z)]
  congr 1
  apply (inhomogeneousCochains A₁).moduleCat_iCycles_injective 2
  change iCocycles A₁ 2 _ = iCocycles A₁ 2 _
  rw [(inhomogeneousCochains A₂).moduleCat_iCycles_cyclesMap_apply 2,
    isoCocycles₂_inv_comp_iCocycles_apply, isoCocycles₂_inv_comp_iCocycles_apply]
  rfl

/-- **Multiplication Additivity in `H^2(C × C, k)`**: for any finite cyclic group `C = ⟨g⟩` and
multiplication `mul : C × C →* C`, `mul^*(t_g) = pr₁^*(t_g) + pr₂^*(t_g)`
(`\label{lem:sct-srg-det-add}`). -/
theorem map_mul_cyclicGenTwo {k C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    groupCohomology.map (mulMonoidHom : C × C →* C) (𝟙 (Rep.trivial k (C × C) k)) 2
        (cyclicGenTwo k g hg) =
      groupCohomology.map (MonoidHom.fst C C) (𝟙 (Rep.trivial k (C × C) k)) 2
        (cyclicGenTwo k g hg) +
      groupCohomology.map (MonoidHom.snd C C) (𝟙 (Rep.trivial k (C × C) k)) 2
        (cyclicGenTwo k g hg) := by
  let A := Rep.trivial k C k
  rw [cyclicGenTwo_eq_H2π, map_H2π_trivial', map_H2π_trivial',
    map_H2π_trivial', ← map_add, H2π_eq_iff]
  refine ⟨fun p ↦ -(((cyclicLog g hg p.1 + cyclicLog g hg p.2) / orderOf g : ℕ) : k),
    funext fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ↦ ?_⟩
  change (-(↑((cyclicLog g hg y₁ + cyclicLog g hg y₂) / orderOf g) : k)) -
      (-(↑((cyclicLog g hg (x₁ * y₁) + cyclicLog g hg (x₂ * y₂)) / orderOf g) : k)) +
      (-(↑((cyclicLog g hg x₁ + cyclicLog g hg x₂) / orderOf g) : k)) =
    carryCocycle A g hg ⟨1, by simp [A, Rep.applyAsHom, sub_hom]⟩ (x₁ * x₂, y₁ * y₂) -
      (carryCocycle A g hg ⟨1, by simp [A, Rep.applyAsHom, sub_hom]⟩ (x₁, y₁) +
       carryCocycle A g hg ⟨1, by simp [A, Rep.applyAsHom, sub_hom]⟩ (x₂, y₂))
  rw [carryCocycle_apply, carryCocycle_apply, carryCocycle_apply,
    cyclicLog_mul, cyclicLog_mul, cyclicLog_mul, cyclicLog_mul]
  set N := orderOf g
  have hN : 0 < N := orderOf_pos g
  set a₁ := cyclicLog g hg x₁; set a₂ := cyclicLog g hg x₂
  set b₁ := cyclicLog g hg y₁; set b₂ := cyclicLog g hg y₂
  have ha₁ : a₁ < N := cyclicLog_lt g hg x₁; have ha₂ : a₂ < N := cyclicLog_lt g hg x₂
  have hb₁ : b₁ < N := cyclicLog_lt g hg y₁; have hb₂ : b₂ < N := cyclicLog_lt g hg y₂
  have hcarry : ∀ u v : ℕ, u < N → v < N →
      (if N ≤ u + v then (1 : ℕ) else 0) = (u + v) / N := fun u v hu hv ↦ by
    split_ifs with h
    · exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · exact (Nat.div_eq_of_lt (by omega)).symm
  have hq : (a₁ + a₂) / N + (b₁ + b₂) / N + ((a₁ + a₂) % N + (b₁ + b₂) % N) / N =
      (a₁ + b₁) / N + (a₂ + b₂) / N + ((a₁ + b₁) % N + (a₂ + b₂) % N) / N := by
    have hL : a₁ + a₂ + (b₁ + b₂) =
        N * ((a₁ + a₂) / N + (b₁ + b₂) / N + ((a₁ + a₂) % N + (b₁ + b₂) % N) / N) +
        ((a₁ + a₂) % N + (b₁ + b₂) % N) % N := by
      have h1 := Nat.div_add_mod (a₁ + a₂) N
      have h2 := Nat.div_add_mod (b₁ + b₂) N
      have h3 := Nat.div_add_mod ((a₁ + a₂) % N + (b₁ + b₂) % N) N
      linarith
    have hR : a₁ + b₁ + (a₂ + b₂) =
        N * ((a₁ + b₁) / N + (a₂ + b₂) / N + ((a₁ + b₁) % N + (a₂ + b₂) % N) / N) +
        ((a₁ + b₁) % N + (a₂ + b₂) % N) % N := by
      have h1 := Nat.div_add_mod (a₁ + b₁) N
      have h2 := Nat.div_add_mod (a₂ + b₂) N
      have h3 := Nat.div_add_mod ((a₁ + b₁) % N + (a₂ + b₂) % N) N
      linarith
    have hmod : ((a₁ + a₂) % N + (b₁ + b₂) % N) % N = ((a₁ + b₁) % N + (a₂ + b₂) % N) % N := by
      rw [← Nat.add_mod, ← Nat.add_mod]; congr 1; ring
    have hmul : N * ((a₁ + a₂) / N + (b₁ + b₂) / N + ((a₁ + a₂) % N + (b₁ + b₂) % N) / N) =
        N * ((a₁ + b₁) / N + (a₂ + b₂) / N + ((a₁ + b₁) % N + (a₂ + b₂) % N) / N) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left hN hmul
  have hcast : (((a₁ + a₂) / N + (b₁ + b₂) / N + ((a₁ + a₂) % N + (b₁ + b₂) % N) / N : ℕ) : k) =
      (((a₁ + b₁) / N + (a₂ + b₂) / N + ((a₁ + b₁) % N + (a₂ + b₂) % N) / N : ℕ) : k) :=
    congrArg (Nat.cast : ℕ → k) hq
  push_cast at hcast
  have hite : ∀ u v : ℕ, u < N → v < N →
      (if N ≤ u + v then (1 : k) else 0) = (((u + v) / N : ℕ) : k) := fun u v hu hv ↦ by
    rw [← hcarry u v hu hv]; split_ifs <;> simp
  rw [hite _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN), hite _ _ ha₁ hb₁, hite _ _ ha₂ hb₂]
  linear_combination -hcast

/-- Pullback along the `N`-fold product `u ↦ ∏ i, u i` sends `t` to `∑ i, pr_i^*(t)` whenever
`mul^*(t) = pr₁^*(t) + pr₂^*(t)` (`\label{lem:sct-srg-det-add}`). -/
theorem map_finset_prod_eq_sum {k C : Type u} [CommRing k] [CommGroup C]
    (t : groupCohomology (Rep.trivial k C k) 2)
    (hmul : groupCohomology.map (mulMonoidHom : C × C →* C) (𝟙 (Rep.trivial k (C × C) k)) 2 t =
      groupCohomology.map (MonoidHom.fst C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t +
      groupCohomology.map (MonoidHom.snd C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t)
    (N : ℕ) :
    groupCohomology.map
        ({ toFun := fun u : Fin N → C ↦ ∏ i, u i
           map_one' := by simp
           map_mul' := fun _ _ ↦ Finset.prod_mul_distrib } : (Fin N → C) →* C)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t =
      torusChernClass t N 1 := by
  rw [torusChernClass_one]
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have htriv : ({ toFun := fun u : Fin 0 → C ↦ ∏ i, u i
                    map_one' := by simp
                    map_mul' := fun _ _ ↦ Finset.prod_mul_distrib } : (Fin 0 → C) →* C) =
        (1 : PUnit →* C).comp (1 : (Fin 0 → C) →* PUnit) := MonoidHom.ext fun _ ↦ by simp
    have hzero : groupCohomology.map (1 : PUnit →* C) (𝟙 (Rep.trivial k PUnit k)) 2 t = 0 :=
      @Subsingleton.elim _ (subsingleton_groupCohomology_punit k 1) _ 0
    rw [map_congr_id_trivial htriv, ← map_comp_id_trivial, hzero, map_zero]
  | succ N ih =>
    let prodN : (Fin N → C) →* C :=
      { toFun := fun u ↦ ∏ i, u i
        map_one' := by simp
        map_mul' := fun _ _ ↦ Finset.prod_mul_distrib }
    let prodS : (Fin (N + 1) → C) →* C :=
      { toFun := fun u ↦ ∏ i, u i
        map_one' := by simp
        map_mul' := fun _ _ ↦ Finset.prod_mul_distrib }
    let tail : (Fin (N + 1) → C) →* (Fin N → C) :=
      { toFun := fun u i ↦ u i.succ
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let split : (Fin (N + 1) → C) →* (C × C) :=
      MonoidHom.prod (Pi.evalMonoidHom (fun _ ↦ C) 0) (prodN.comp tail)
    have hfac : prodS = mulMonoidHom.comp split := MonoidHom.ext fun u ↦ Fin.prod_univ_succ u
    have h1 : (MonoidHom.fst C C).comp split = Pi.evalMonoidHom (fun _ ↦ C) 0 :=
      MonoidHom.ext fun _ ↦ rfl
    have h2 : (MonoidHom.snd C C).comp split = prodN.comp tail :=
      MonoidHom.ext fun _ ↦ rfl
    change groupCohomology.map prodS (𝟙 (Rep.trivial k (Fin (N + 1) → C) k)) 2 t = _
    rw [map_congr_id_trivial hfac, ← map_comp_id_trivial, hmul, map_add,
      map_comp_id_trivial, map_congr_id_trivial h1,
      map_comp_id_trivial, map_congr_id_trivial h2, ← map_comp_id_trivial, ih,
      map_sum, Fin.sum_univ_succ]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Pi.evalMonoidHom (fun _ ↦ C) i).comp tail = Pi.evalMonoidHom (fun _ ↦ C) i.succ :=
      MonoidHom.ext fun _ ↦ rfl
    rw [map_comp_id_trivial, map_congr_id_trivial hi]

/-- **Global First Chern Class on `GL_N(Fq)`** for ALL `N : ℕ`:
`c_1 = det^*(canonicalGenTwo ζ) ∈ H^2(GL_N(Fq); ZMod n)` (`\label{def:sct-srg-gl-chern}`). -/
@[expose] def glFirstChernClass {n : ℕ} {Fq : Type} [Field Fq] [Fintype Fq]
    (ζ : Fqˣ) (hζ : orderOf ζ = n) (N : ℕ) :
    groupCohomology (Rep.trivial (ZMod n) (GL (Fin N) Fq) (ZMod n)) 2 :=
  let _ := Classical.decEq Fq
  groupCohomology.map (GeneralLinearGroup.det : GL (Fin N) Fq →* Fqˣ)
    (𝟙 (Rep.trivial (ZMod n) (GL (Fin N) Fq) (ZMod n))) 2 (canonicalGenTwo ζ hζ)

/-- Restriction of `glFirstChernClass` to the diagonal torus recovers `torusChernClass _ N 1`
for ALL `N : ℕ` (`\label{prop:sct-srg-gl-chern}`). -/
theorem res_diagonalTorusHom_glFirstChernClass {n : ℕ} {Fq : Type} [Field Fq]
    [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = n) (N : ℕ) :
    let _ := Classical.decEq Fq
    groupCohomology.map (diagonalTorusHom Fq N)
        (𝟙 (Rep.trivial (ZMod n) (Fin N → Fqˣ) (ZMod n))) 2 (glFirstChernClass ζ hζ N) =
      torusChernClass (canonicalGenTwo ζ hζ) N 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  obtain ⟨u, hu⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ hζ g hg
  have hmul : groupCohomology.map (mulMonoidHom : Fqˣ × Fqˣ →* Fqˣ)
        (𝟙 (Rep.trivial (ZMod n) (Fqˣ × Fqˣ) (ZMod n))) 2 (canonicalGenTwo ζ hζ) =
      groupCohomology.map (MonoidHom.fst Fqˣ Fqˣ)
        (𝟙 (Rep.trivial (ZMod n) (Fqˣ × Fqˣ) (ZMod n))) 2 (canonicalGenTwo ζ hζ) +
      groupCohomology.map (MonoidHom.snd Fqˣ Fqˣ)
        (𝟙 (Rep.trivial (ZMod n) (Fqˣ × Fqˣ) (ZMod n))) 2 (canonicalGenTwo ζ hζ) := by
    rw [hu, map_smul, map_smul, map_smul, map_mul_cyclicGenTwo g hg, smul_add]
  have hdet : (GeneralLinearGroup.det : GL (Fin N) Fq →* Fqˣ).comp (diagonalTorusHom Fq N) =
      { toFun := fun u : Fin N → Fqˣ ↦ ∏ i, u i
        map_one' := by simp
        map_mul' := fun _ _ ↦ Finset.prod_mul_distrib } :=
    MonoidHom.ext fun u ↦ det_diagonalTorusHom Fq N u
  change groupCohomology.map (diagonalTorusHom Fq N)
      (𝟙 (Rep.trivial (ZMod n) (Fin N → Fqˣ) (ZMod n))) 2
      (groupCohomology.map (GeneralLinearGroup.det : GL (Fin N) Fq →* Fqˣ)
        (𝟙 (Rep.trivial (ZMod n) (GL (Fin N) Fq) (ZMod n))) 2 (canonicalGenTwo ζ hζ)) = _
  rw [map_comp_id_trivial, map_congr_id_trivial hdet]
  exact map_finset_prod_eq_sum (canonicalGenTwo ζ hζ) hmul N

/-- **Canonical Mod-`r^m` Chern Classes of `GL_N(Fq)`** (`r ≠ 2`, `1 ≤ m`, `N < r`):
the unique class `c_i ∈ H^{2i}(GL_N(Fq); ZMod (r^m))` restricting to `e_i(t_1, …, t_N)` on the
diagonal torus `T_N(Fq)` (`\label{def:sct-srg-gl-chern}`). -/
def glChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fq) (ZMod (r ^ m))) (2 * i) :=
  let _ := Classical.decEq Fq
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1
    exact dvd_trans (dvd_pow_self r (by omega)) h1
  (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr (2 * i)).symm
    ⟨torusChernClass (canonicalGenTwo ζ hζ) N i, fun w ↦
      map_permTorusHom_torusChernClass (canonicalGenTwo ζ hζ) N i w⟩

/-- Restriction of `glChernClass` to `T_N(Fq)` equals `torusChernClass (canonicalGenTwo ζ) N i`
(`\label{thm:sct-srg-gl-chern}`). -/
@[simp] theorem res_diagonalTorusHom_glChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    let _ := Classical.decEq Fq
    groupCohomology.map (diagonalTorusHom Fq N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fqˣ) (ZMod (r ^ m)))) (2 * i)
        (glChernClass hr2 hm ζ hζ N hNr i) =
      torusChernClass (canonicalGenTwo ζ hζ) N i := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1
    exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  have h := congrArg Subtype.val ((glTorusDetectionEquiv hr2 hdvd
    (isUnit_zmod_pow_of_coprime hm) N hNr (2 * i)).apply_symm_apply
    ⟨torusChernClass (canonicalGenTwo ζ hζ) N i, fun w ↦
      map_permTorusHom_torusChernClass (canonicalGenTwo ζ hζ) N i w⟩)
  rwa [coe_glTorusDetectionEquiv_apply] at h

theorem glChernClass_zero {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) :
    glChernClass hr2 hm ζ hζ N hNr 0 =
      (H0IsoOfIsTrivial (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fq) (ZMod (r ^ m)))).inv 1 := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr 0).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply]
  change groupCohomology.map (diagonalTorusHom Fq N)
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fqˣ) (ZMod (r ^ m)))) (2 * 0)
      (glChernClass hr2 hm ζ hζ N hNr 0) = _
  rw [res_diagonalTorusHom_glChernClass, torusChernClass_zero]
  apply of_eq_iff
  rw [← cohomologyRingMap_of]
  change (1 : CohomologyRing (ZMod (r ^ m)) (Fin N → Fqˣ)) =
    cohomologyRingMap (k := ZMod (r ^ m)) (diagonalTorusHom Fq N) 1
  rw [map_one]

theorem glChernClass_one_eq_glFirstChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) :
    glChernClass hr2 hm ζ hζ N hNr 1 = glFirstChernClass ζ hζ N := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr 2).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply]
  change groupCohomology.map (diagonalTorusHom Fq N)
      (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fqˣ) (ZMod (r ^ m)))) (2 * 1)
      (glChernClass hr2 hm ζ hζ N hNr 1) = _
  rw [res_diagonalTorusHom_glChernClass, res_diagonalTorusHom_glFirstChernClass]

theorem glChernClass_eq_zero_of_gt {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    {N i : ℕ} (hNr : N < r) (hi : N < i) :
    glChernClass hr2 hm ζ hζ N hNr i = 0 := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr (2 * i)).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, res_diagonalTorusHom_glChernClass,
    torusChernClass_eq_zero_of_gt _ hi, map_zero]
  rfl

/-- Polynomial algebra homomorphism `(ZMod (r^m))[c_1, …, c_N] →ₐ H^{2*}(GL_N(Fq); ZMod (r^m))`
sending `X i ↦ glChernClass (i + 1)` (`\label{thm:sct-srg-gl-chern}`). -/
@[expose] def glEvenChernPolyHom {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) :
    MvPolynomial (Fin N) (ZMod (r ^ m)) →ₐ[ZMod (r ^ m)]
      evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fq) :=
  MvPolynomial.aeval fun i : Fin N ↦
    evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) (i.val + 1) (glChernClass hr2 hm ζ hζ N hNr (i.val + 1))

@[simp] theorem glEvenChernPolyHom_X {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : Fin N) :
    glEvenChernPolyHom hr2 hm ζ hζ N hNr (MvPolynomial.X i) =
      evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) (i.val + 1)
        (glChernClass hr2 hm ζ hζ N hNr (i.val + 1)) :=
  MvPolynomial.aeval_X _ i

/-- Restriction of `glEvenChernPolyHom` to `T_N(Fq)` equals `torusEsymmPolyHom`, hence
`glEvenChernPolyHom` is injective (`\label{thm:sct-srg-gl-chern}`). -/
theorem res_diagonalTorusHom_glEvenChernPolyHom {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (P : MvPolynomial (Fin N) (ZMod (r ^ m))) :
    let _ := Classical.decEq Fq
    evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fq) (diagonalTorusHom Fq N)
        (glEvenChernPolyHom hr2 hm ζ hζ N hNr P) =
      (torusEsymmPolyHom (canonicalGenTwo ζ hζ) N P).1 := by
  classical
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  have hhom : (evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fq) (diagonalTorusHom Fq N)).comp
        (glEvenChernPolyHom hr2 hm ζ hζ N hNr) =
      (weylInvariantEvenSubalgebra (ZMod (r ^ m)) Fqˣ N).val.comp
        (torusEsymmPolyHom (canonicalGenTwo ζ hζ) N) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, glEvenChernPolyHom, MvPolynomial.aeval_X,
      evenCohomologyRingMap_evenOf, res_diagonalTorusHom_glChernClass]
    change evenOf (ZMod (r ^ m)) (Fin N → Fqˣ) (i.val + 1)
        (torusChernClass (canonicalGenTwo ζ hζ) N (i.val + 1)) =
      torusEvenPolyHom (canonicalGenTwo ζ hζ) N
        ((MvPolynomial.esymmAlgEquiv (Fin N) (ZMod (r ^ m)) (Fintype.card_fin N)
          (MvPolynomial.X i)).1)
    have hX := MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin N) (R := ZMod (r ^ m))
      (Fintype.card_fin N) i
    rw [← hX, AlgEquiv.apply_symm_apply, evenOf_torusChernClass]
  exact AlgHom.congr_fun hhom P

theorem glEvenChernPolyHom_injective {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) :
    Function.Injective (glEvenChernPolyHom hr2 hm ζ hζ N hNr) := by
  classical
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  intro P Q hPQ
  exact torusEsymmPolyHom_injective (torusEvenPolyHom_canonical_injective ζ hζ N)
    (Subtype.ext (by
      rw [← res_diagonalTorusHom_glEvenChernPolyHom hr2 hm ζ hζ N hNr P,
        ← res_diagonalTorusHom_glEvenChernPolyHom hr2 hm ζ hζ N hNr Q, hPQ]))

/-- Product torus detection injectivity on `GL_a(Fq) × GL_b(Fq)` when `a < r` and `b < r`
(`\label{thm:sct-srg-whitney}`). -/
theorem glProdTorusDetection_injective {k Fq : Type} [CommRing k] [Field Fq] [Fintype Fq]
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hdvd : r ∣ Fintype.card Fq - 1)
    (hunit : ∀ m : ℕ, Nat.Coprime r m → IsUnit (m : k))
    {a b : ℕ} (ha : a < r) (hb : b < r) (d : ℕ) :
    Function.Injective
      (groupCohomology.map (MonoidHom.prodMap (diagonalTorusHom Fq a) (diagonalTorusHom Fq b))
        (A := Rep.trivial k (GL (Fin a) Fq × GL (Fin b) Fq) k)
        (B := Rep.trivial k ((Fin a → Fqˣ) × (Fin b → Fqˣ)) k)
        (𝟙 (Rep.trivial k ((Fin a → Fqˣ) × (Fin b → Fqˣ)) k)) d) := by
  let Pa := (glAbelianSylowTorus r hr2 Fq hdvd a ha).toSubgroup
  let Pb := (glAbelianSylowTorus r hr2 Fq hdvd b hb).toSubgroup
  let P : Subgroup (GL (Fin a) Fq × GL (Fin b) Fq) := Pa.prod Pb
  have hPa_cop : Nat.Coprime r Pa.index := by
    have hmul : Nat.card Pa * Pa.index = Nat.card (GL (Fin a) Fq) := Subgroup.card_mul_index Pa
    have hcard : Nat.card Pa = r ^ (Nat.card (GL (Fin a) Fq)).factorization r :=
      Sylow.card_eq_multiplicity (glAbelianSylowTorus r hr2 Fq hdvd a ha)
    have hidx : Pa.index =
        Nat.card (GL (Fin a) Fq) / r ^ (Nat.card (GL (Fin a) Fq)).factorization r := by
      rw [← hcard, ← hmul, Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hidx]
    exact Nat.coprime_ordCompl (Fact.out : r.Prime) Nat.card_pos.ne'
  have hPb_cop : Nat.Coprime r Pb.index := by
    have hmul : Nat.card Pb * Pb.index = Nat.card (GL (Fin b) Fq) := Subgroup.card_mul_index Pb
    have hcard : Nat.card Pb = r ^ (Nat.card (GL (Fin b) Fq)).factorization r :=
      Sylow.card_eq_multiplicity (glAbelianSylowTorus r hr2 Fq hdvd b hb)
    have hidx : Pb.index =
        Nat.card (GL (Fin b) Fq) / r ^ (Nat.card (GL (Fin b) Fq)).factorization r := by
      rw [← hcard, ← hmul, Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hidx]
    exact Nat.coprime_ordCompl (Fact.out : r.Prime) Nat.card_pos.ne'
  have hP_idx : P.index = Pa.index * Pb.index := Subgroup.index_prod Pa Pb
  have hP_unit : IsUnit (P.index : k) := hunit P.index (hP_idx ▸ hPa_cop.mul_right hPb_cop)
  let eqP := equivStableOfIsUnitIndex P hP_unit
    (Rep.trivial k (GL (Fin a) Fq × GL (Fin b) Fq) k) d
  let inclP : P →* ((Fin a → Fqˣ) × (Fin b → Fqˣ)) :=
    { toFun := fun ⟨⟨A, B⟩, hA, hB⟩ ↦
        (fun i ↦ Units.mk0 ((A : Matrix (Fin a) (Fin a) Fq) i i) (by
          obtain ⟨u, hu⟩ := mem_diagonalSubgroup_iff.mp hA
          dsimp only at hu; rw [← hu]; simp),
         fun j ↦ Units.mk0 ((B : Matrix (Fin b) (Fin b) Fq) j j) (by
          obtain ⟨v, hv⟩ := mem_diagonalSubgroup_iff.mp hB
          dsimp only at hv; rw [← hv]; simp))
      map_one' := Prod.ext (funext fun _ ↦ Units.ext (by simp))
        (funext fun _ ↦ Units.ext (by simp))
      map_mul' := fun ⟨⟨A₁, B₁⟩, hA₁, hB₁⟩ ⟨⟨A₂, B₂⟩, hA₂, hB₂⟩ ↦ by
        obtain ⟨u₁, hu₁⟩ := mem_diagonalSubgroup_iff.mp hA₁
        obtain ⟨u₂, hu₂⟩ := mem_diagonalSubgroup_iff.mp hA₂
        obtain ⟨v₁, hv₁⟩ := mem_diagonalSubgroup_iff.mp hB₁
        obtain ⟨v₂, hv₂⟩ := mem_diagonalSubgroup_iff.mp hB₂
        subst hu₁ hu₂ hv₁ hv₂
        exact Prod.ext (funext fun i ↦ Units.ext (by simp [← map_mul]))
          (funext fun j ↦ Units.ext (by simp [← map_mul])) }
  have hfac : (MonoidHom.prodMap (diagonalTorusHom Fq a) (diagonalTorusHom Fq b)).comp inclP =
      P.subtype := MonoidHom.ext fun ⟨⟨A, B⟩, hA, hB⟩ ↦ by
    obtain ⟨u, hu⟩ := mem_diagonalSubgroup_iff.mp hA
    obtain ⟨v, hv⟩ := mem_diagonalSubgroup_iff.mp hB
    dsimp only at hu hv
    subst hu hv
    exact Prod.ext
      (by
        change diagonalTorusHom Fq a _ = diagonalTorusHom Fq a _
        congr 1; funext i; exact Units.ext (by simp [inclP]))
      (by
        change diagonalTorusHom Fq b _ = diagonalTorusHom Fq b _
        congr 1; funext j; exact Units.ext (by simp [inclP]))
  intro x y hxy
  apply eqP.injective; apply Subtype.ext
  rw [coe_equivStableOfIsUnitIndex_apply, coe_equivStableOfIsUnitIndex_apply]
  change groupCohomology.map P.subtype (𝟙 (Rep.trivial k P k)) d x =
    groupCohomology.map P.subtype (𝟙 (Rep.trivial k P k)) d y
  have hpt : ∀ z : groupCohomology (Rep.trivial k (GL (Fin a) Fq × GL (Fin b) Fq) k) d,
      groupCohomology.map P.subtype (𝟙 (Rep.trivial k P k)) d z =
        groupCohomology.map inclP (𝟙 (Rep.trivial k P k)) d
          (groupCohomology.map (MonoidHom.prodMap (diagonalTorusHom Fq a) (diagonalTorusHom Fq b))
            (𝟙 (Rep.trivial k ((Fin a → Fqˣ) × (Fin b → Fqˣ)) k)) d z) := fun z ↦ by
    rw [map_comp_id_trivial, map_congr_id_trivial hfac]
  rw [hpt x, hpt y, hxy]

/-- **Whitney Sum Formula on `GL_N(Fq)`** (`a + b < r`):
`(blockDirectSumHom Fq a b)^*(c_k) = ∑_{p=0}^k pr₁^*(c_p) ⌣ pr₂^*(c_{k-p})`
(`\label{thm:sct-srg-whitney}`). -/
theorem glChernClass_blockDirectSum {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    {a b : ℕ} (hab : a + b < r) (k : ℕ) :
    groupCohomology.map (blockDirectSumHom Fq a b)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin a) Fq × GL (Fin b) Fq) (ZMod (r ^ m)))) (2 * k)
        (glChernClass hr2 hm ζ hζ (a + b) hab k) =
      ∑ p : Fin (k + 1),
        trivialCup (ZMod (r ^ m)) (GL (Fin a) Fq × GL (Fin b) Fq)
          (2 * p.val) (2 * (k - p.val)) (2 * k) (by omega)
          (groupCohomology.map (MonoidHom.fst (GL (Fin a) Fq) (GL (Fin b) Fq))
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin a) Fq × GL (Fin b) Fq) (ZMod (r ^ m))))
            (2 * p.val) (glChernClass hr2 hm ζ hζ a (by omega) p.val))
          (groupCohomology.map (MonoidHom.snd (GL (Fin a) Fq) (GL (Fin b) Fq))
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin a) Fq × GL (Fin b) Fq) (ZMod (r ^ m))))
            (2 * (k - p.val)) (glChernClass hr2 hm ζ hζ b (by omega) (k - p.val))) := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  let ιProd := MonoidHom.prodMap (diagonalTorusHom Fq a) (diagonalTorusHom Fq b)
  apply glProdTorusDetection_injective hr2 hdvd (isUnit_zmod_pow_of_coprime hm)
    (by omega : a < r) (by omega : b < r) (2 * k)
  have hsq : (blockDirectSumHom Fq a b).comp ιProd =
      (diagonalTorusHom Fq (a + b)).comp (torusBlockSumHom Fqˣ a b) :=
    MonoidHom.ext fun ⟨u, v⟩ ↦ blockDirectSumHom_diagonalTorusHom Fq a b u v
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glChernClass, torusChernClass_blockSum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  apply of_eq_iff
  rw [← cohomologyRingMap_of, of_trivialCup_eq_mul, of_trivialCup_eq_mul, map_mul,
    cohomologyRingMap_of, cohomologyRingMap_of]
  congr 1
  · congr 1
    have h1 : (MonoidHom.fst (GL (Fin a) Fq) (GL (Fin b) Fq)).comp ιProd =
        (diagonalTorusHom Fq a).comp (MonoidHom.fst (Fin a → Fqˣ) (Fin b → Fqˣ)) :=
      MonoidHom.ext fun _ ↦ rfl
    rw [map_comp_id_trivial, map_congr_id_trivial h1, ← map_comp_id_trivial,
      res_diagonalTorusHom_glChernClass]
  · congr 1
    have h2 : (MonoidHom.snd (GL (Fin a) Fq) (GL (Fin b) Fq)).comp ιProd =
        (diagonalTorusHom Fq b).comp (MonoidHom.snd (Fin a → Fqˣ) (Fin b → Fqˣ)) :=
      MonoidHom.ext fun _ ↦ rfl
    rw [map_comp_id_trivial, map_congr_id_trivial h2, ← map_comp_id_trivial,
      res_diagonalTorusHom_glChernClass]

/-- **Stabilization of `glChernClass`** along `GL_N(Fq) ↪ GL_{N+1}(Fq)` (`N + 1 < r`)
(`\label{thm:sct-srg-whitney}`). -/
theorem glChernClass_stabilizeGL {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    {N : ℕ} (hNr : N + 1 < r) (i : ℕ) :
    groupCohomology.map (stabilizeGLHom Fq N)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fq) (ZMod (r ^ m)))) (2 * i)
        (glChernClass hr2 hm ζ hζ (N + 1) hNr i) =
      glChernClass hr2 hm ζ hζ N (by omega) i := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N (by omega)
    (2 * i)).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply,
    res_diagonalTorusHom_glChernClass]
  have hsq : (stabilizeGLHom Fq N).comp (diagonalTorusHom Fq N) =
      (diagonalTorusHom Fq (N + 1)).comp
        ((torusBlockSumHom Fqˣ N 1).comp (MonoidHom.inl (Fin N → Fqˣ) (Fin 1 → Fqˣ))) :=
    MonoidHom.ext fun u ↦ stabilizeGLHom_diagonalTorusHom Fq N u
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glChernClass]
  exact torusChernClass_stabilize (canonicalGenTwo ζ hζ) N i

/-- **Classifying-space Chern classes** `c_i ∈ H^{2i}(BGL_N(Fq); ZMod (r^m))` restricting to
`classifyingTorusChernClass` on `BT_N(Fq)` (`\label{prop:sct-srg-classifying}`). -/
@[expose] def classifyingGlChernClass {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    (TopCat.of (TauCeti.classifyingSpace (GL (Fin N) Fq))).singularCohomology
      (ModuleCat.of (ZMod (r ^ m)) (ZMod (r ^ m))) (ZMod (r ^ m))
      (ModuleCat.of (ZMod (r ^ m)) (ZMod (r ^ m))) (2 * i) :=
  (glClassifyingCohomologyIso (ZMod (r ^ m)) Fq (ZMod (r ^ m)) N (2 * i)).inv
    (glChernClass hr2 hm ζ hζ N hNr i)

theorem classifyingGlChernClass_res_diagonalTorus {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm : 1 ≤ m) {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod (r ^ m)) (ZMod (r ^ m))) (k := ZMod (r ^ m))
        (M := ModuleCat.of (ZMod (r ^ m)) (ZMod (r ^ m)))
        (TopCat.ofHom (diagonalTorusClassifyingMap Fq N)) (2 * i)
        (classifyingGlChernClass hr2 hm ζ hζ N hNr i) =
      classifyingTorusChernClass ζ hζ N i := by
  classical
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (torusClassifyingCohomologyIso (ZMod (r ^ m)) Fq (ZMod (r ^ m)) N (2 * i)).toLinearEquiv
    |>.injective
  have hnat := ConcreteCategory.congr_hom
    (glClassifyingCohomologyIso_diagonalTorus_naturality (ZMod (r ^ m)) Fq (ZMod (r ^ m)) N (2 * i))
    (classifyingGlChernClass hr2 hm ζ hζ N hNr i)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat
  change (torusClassifyingCohomologyIso (ZMod (r ^ m)) Fq (ZMod (r ^ m)) N (2 * i)).hom _ =
    (torusClassifyingCohomologyIso (ZMod (r ^ m)) Fq (ZMod (r ^ m)) N (2 * i)).hom _
  rw [hnat, torusClassifyingCohomologyIso_hom_classifyingTorusChernClass]
  simp only [classifyingGlChernClass]
  rw [CategoryTheory.Iso.inv_hom_id_apply]
  exact res_diagonalTorusHom_glChernClass hr2 hm ζ hζ N hNr i

/-- **Field-Extension Naturality** of `glChernClass`: any ring homomorphism `f : Fq₁ →+* Fq₂`
sending `ζ₁ ↦ ζ₂` pulls `glChernClass ζ₂ i` back to `glChernClass ζ₁ i`
(`\label{thm:sct-srg-galois-coh}`). -/
theorem map_glChernClass_of_ringHom {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq₁ Fq₂ : Type} [Field Fq₁] [Fintype Fq₁] [Field Fq₂] [Fintype Fq₂]
    (ζ₁ : Fq₁ˣ) (hζ₁ : orderOf ζ₁ = r ^ m) (ζ₂ : Fq₂ˣ) (hζ₂ : orderOf ζ₂ = r ^ m)
    (f : Fq₁ →+* Fq₂) (hf : Units.map f.toMonoidHom ζ₁ = ζ₂) (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology.map (GeneralLinearGroup.map (n := Fin N) f)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fq₁) (ZMod (r ^ m)))) (2 * i)
        (glChernClass hr2 hm ζ₂ hζ₂ N hNr i) =
      glChernClass hr2 hm ζ₁ hζ₁ N hNr i := by
  classical
  have hdvd : r ∣ Fintype.card Fq₁ - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fq₁ˣ := by rw [← hζ₁]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr (2 * i)).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply,
    res_diagonalTorusHom_glChernClass]
  have hsq : (GeneralLinearGroup.map (n := Fin N) f).comp (diagonalTorusHom Fq₁ N) =
      (diagonalTorusHom Fq₂ N).comp (piMapMonoidHom fun _ : Fin N ↦ Units.map f.toMonoidHom) :=
    (map_comp_diagonalTorusHom f N).trans (congrArg _ (MonoidHom.ext fun _ ↦ rfl))
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glChernClass]
  apply of_eq_iff
  rw [← coe_evenOf, ← evenCohomologyRingMap_evenOf, evenOf_torusChernClass, ← coe_evenOf,
    evenOf_torusChernClass]
  apply congrArg Subtype.val
  have hhom : (evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fq₂ˣ)
        (piMapMonoidHom fun _ : Fin N ↦ Units.map f.toMonoidHom)).comp
        (torusEvenPolyHom (canonicalGenTwo ζ₂ hζ₂) N) =
      torusEvenPolyHom (canonicalGenTwo ζ₁ hζ₁) N := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, torusEvenPolyHom_X, evenCohomologyRingMap_evenOf]
    congr 1
    have hcomm : (Pi.evalMonoidHom (fun _ ↦ Fq₂ˣ) j).comp
        (piMapMonoidHom fun _ : Fin N ↦ Units.map f.toMonoidHom) =
        (Units.map f.toMonoidHom).comp (Pi.evalMonoidHom (fun _ ↦ Fq₁ˣ) j) :=
      MonoidHom.ext fun _ ↦ rfl
    have hf_gen : groupCohomology.map (Units.map f.toMonoidHom)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) Fq₁ˣ (ZMod (r ^ m)))) 2 (canonicalGenTwo ζ₂ hζ₂) =
        canonicalGenTwo ζ₁ hζ₁ := by
      rw [← map_resTrivialSelf_eq]
      exact map_canonicalGenTwo ζ₁ hζ₁ ζ₂ hζ₂ (Units.map f.toMonoidHom) hf
    change groupCohomology.map (piMapMonoidHom fun _ : Fin N ↦ Units.map f.toMonoidHom)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fq₁ˣ) (ZMod (r ^ m)))) 2
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ Fq₂ˣ) j)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fq₂ˣ) (ZMod (r ^ m)))) 2
          (canonicalGenTwo ζ₂ hζ₂)) = _
    rw [map_comp_id_trivial, map_congr_id_trivial hcomm, ← map_comp_id_trivial, hf_gen]
  exact AlgHom.congr_fun hhom (MvPolynomial.esymm (Fin N) (ZMod (r ^ m)) i)

/-- **Galois Equivariance on `GL_N(Fq)`**: if `σ : Fq →+* Fq` satisfies `σ(ζ) = ζ^c`, then
`(GL_N(σ))^*(c_i) = c^i • c_i` (`\label{thm:sct-srg-galois-coh}`). -/
theorem map_glChernClass_pow {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    (σ : Fq →+* Fq) (c : ℕ) (hσ : Units.map σ.toMonoidHom ζ = ζ ^ c)
    (N : ℕ) (hNr : N < r) (i : ℕ) :
    groupCohomology.map (GeneralLinearGroup.map (n := Fin N) σ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (GL (Fin N) Fq) (ZMod (r ^ m)))) (2 * i)
        (glChernClass hr2 hm ζ hζ N hNr i) =
      ((c : ZMod (r ^ m)) ^ i) • glChernClass hr2 hm ζ hζ N hNr i := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm) N hNr (2 * i)).injective
  apply Subtype.ext
  rw [map_smul, Submodule.coe_smul, coe_glTorusDetectionEquiv_apply,
    coe_glTorusDetectionEquiv_apply, res_diagonalTorusHom_glChernClass]
  have hsq : (GeneralLinearGroup.map (n := Fin N) σ).comp (diagonalTorusHom Fq N) =
      (diagonalTorusHom Fq N).comp (piMapMonoidHom fun _ : Fin N ↦ Units.map σ.toMonoidHom) :=
    (map_comp_diagonalTorusHom σ N).trans (congrArg _ (MonoidHom.ext fun _ ↦ rfl))
  rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    res_diagonalTorusHom_glChernClass]
  exact map_pi_torusChernClass_of_smul (canonicalGenTwo ζ hζ) (Units.map σ.toMonoidHom)
    (c : ZMod (r ^ m))
    (by
      rw [← map_resTrivialSelf_eq]
      exact map_canonicalGenTwo_pow ζ hζ (Units.map σ.toMonoidHom) c hσ)
    N i

/-- **Modulus Coherence (`m₁ ≤ m₂`, e.g. `m + 1 → m`) on `GL_N(Fq)`**: coefficient reduction
`ZMod (r^m₂) →+* ZMod (r^m₁)` carries `glChernClass ζ₂ i` to `glChernClass (ζ₂ ^ r^(m₂-m₁)) i`
(`\label{thm:sct-srg-galois-coh}`). -/
theorem cohomologyCoeffMap_glChernClass {r m₁ m₂ : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) {Fq : Type} [Field Fq] [Fintype Fq]
    (ζ₂ : Fqˣ) (hζ₂ : orderOf ζ₂ = r ^ m₂) (ζ₁ : Fqˣ) (hζ₁ : orderOf ζ₁ = r ^ m₁)
    (hpow : ζ₁ = ζ₂ ^ (r ^ (m₂ - m₁))) (N : ℕ) (hNr : N < r) (i : ℕ) :
    cohomologyCoeffMap (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁))) (GL (Fin N) Fq) (2 * i)
        (glChernClass hr2 (le_trans hm₁ hm₁₂) ζ₂ hζ₂ N hNr i) =
      glChernClass hr2 hm₁ ζ₁ hζ₁ N hNr i := by
  classical
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m₁ ∣ Fintype.card Fqˣ := by rw [← hζ₁]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  have : NeZero (r ^ m₁) := ⟨pow_ne_zero m₁ (Fact.out : r.Prime).ne_zero⟩
  have : NeZero (r ^ m₂) := ⟨pow_ne_zero m₂ (Fact.out : r.Prime).ne_zero⟩
  apply (glTorusDetectionEquiv hr2 hdvd (isUnit_zmod_pow_of_coprime hm₁) N hNr (2 * i)).injective
  apply Subtype.ext
  rw [coe_glTorusDetectionEquiv_apply, coe_glTorusDetectionEquiv_apply,
    res_diagonalTorusHom_glChernClass, ← cohomologyCoeffMap_map, res_diagonalTorusHom_glChernClass]
  have hdiv : r ^ m₂ / r ^ m₁ = r ^ (m₂ - m₁) := by
    rw [← Nat.pow_div hm₁₂ (Fact.out : r.Prime).pos]
  exact cohomologyCoeffMap_torusChernClass (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁)))
    (canonicalGenTwo ζ₂ hζ₂) (canonicalGenTwo ζ₁ hζ₁)
    (cohomologyCoeffMap_canonicalGenTwo (pow_dvd_pow r hm₁₂) ζ₂ hζ₂ ζ₁ hζ₁ (hdiv ▸ hpow)) N i

end FiniteFieldChern

/-! ### 2. Reduced Kronecker–Bott Homomorphism and Cartan–Bott Cohomology Pullback -/

section ReducedBottChern

/-- **Reduced Kronecker–Bott Group Homomorphism**
`GL_N(R) × GL_1(R) →* GL_{N + N}(R)` sending `(A, u) ↦ (A ⊗ u) ⊕ (I_N ⊗ u⁻¹)`:
cancels the trivial-bundle rank term `N · c_1(L)`, preserves determinant, and maps
`E_N(R) × GL_1(R)` directly into `E_{N + N}(R)` (`\label{def:sct-ffg-reduced-bott}`). -/
@[expose] def reducedBottGL (R : Type u) [CommRing R] (N : ℕ) :
    GL (Fin N) R × GL (Fin 1) R →* GL (Fin (N + N)) R where
  toFun p :=
    blockDirectSumHom R N N
      (p.1 * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2),
       Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2)⁻¹)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one, inv_one, one_mul]
    exact map_one (blockDirectSumHom R N N)
  map_mul' p q := by
    rw [← map_mul]; congr 1
    refine Prod.ext ?_ ?_
    · have hcomm : Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2) * q.1 =
          q.1 * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2) := by
        apply Units.ext; ext i j
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      calc (p.1 * q.1) * Matrix.GeneralLinearGroup.scalar (Fin N)
            (GeneralLinearGroup.det (p.2 * q.2))
          = p.1 * (q.1 * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2)) *
              Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det q.2) := by
            rw [map_mul, map_mul]; group
        _ = (p.1 * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2)) *
              (q.1 * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det q.2)) := by
            rw [← hcomm]; group
    · change Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det (p.2 * q.2))⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det p.2)⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det q.2)⁻¹
      rw [map_mul, _root_.mul_inv_rev, mul_comm (GeneralLinearGroup.det q.2)⁻¹, map_mul]

/-- Explicit block-diagonal formula for `reducedBottGL` (`\label{def:sct-ffg-reduced-bott}`). -/
theorem reducedBottGL_apply (R : Type u) [CommRing R] (N : ℕ)
    (A : GL (Fin N) R) (u : GL (Fin 1) R) :
    reducedBottGL R N (A, u) =
      blockDirectSumHom R N N
        (A * Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det u),
         Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det u)⁻¹) :=
  rfl

/-- Determinant invariance `det(reducedBottGL R N (A, u)) = det A`
(`\label{thm:sct-ffg-reduced-bott-elem}`). -/
theorem det_reducedBottGL (R : Type u) [CommRing R] (N : ℕ)
    (A : GL (Fin N) R) (u : GL (Fin 1) R) :
    GeneralLinearGroup.det (reducedBottGL R N (A, u)) = GeneralLinearGroup.det A := by
  dsimp only [reducedBottGL, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [det_blockDirectSumHom, map_mul]
  have hsc (v : Rˣ) : GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin N) v) =
      v ^ N := by
    apply Units.ext
    simp [GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.scalar, Matrix.det_diagonal]
  rw [hsc, hsc, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]

/-- Diagonal-torus restriction of `reducedBottGL`: `(diag u, diag v) ↦ diag(u_j v_0, v_0⁻¹)`
(`\label{thm:sct-ffg-reduced-bott-elem}`). -/
theorem reducedBottGL_diagonalTorusHom (R : Type u) [CommRing R] (N : ℕ)
    (u : Fin N → Rˣ) (v : Fin 1 → Rˣ) :
    reducedBottGL R N (diagonalTorusHom R N u, diagonalTorusHom R 1 v) =
      diagonalTorusHom R (N + N)
        (Sum.elim (fun j : Fin N ↦ u j * v 0) (fun _ : Fin N ↦ (v 0)⁻¹) ∘
          finSumFinEquiv.symm) := by
  have hdet : GeneralLinearGroup.det (diagonalTorusHom R 1 v) = v 0 := by
    apply Units.ext; simp
  have h1 : diagonalTorusHom R N u * Matrix.GeneralLinearGroup.scalar (Fin N) (v 0) =
      diagonalTorusHom R N (fun j ↦ u j * v 0) := by
    apply Units.ext; ext i j
    simp only [Units.val_mul, coe_diagonalTorusHom, Matrix.GeneralLinearGroup.scalar,
      Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have h2 : Matrix.GeneralLinearGroup.scalar (Fin N) (v 0)⁻¹ =
      diagonalTorusHom R N (fun _ ↦ (v 0)⁻¹) := by
    apply Units.ext; ext i j; simp [Matrix.GeneralLinearGroup.scalar, coe_diagonalTorusHom]
  dsimp only [reducedBottGL, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hdet, h1, h2, blockDirectSumHom_diagonalTorusHom]

/-- **Elementary-Subgroup Closure of `reducedBottGL` via Whitehead's Lemma**:
for EVERY commutative ring `R`, `A ∈ E_N(R)`, and ARBITRARY unit `u ∈ GL_1(R)` (in particular
any cyclotomic root `ζ ∈ μ_{r^m}(R)`), `reducedBottGL R N (A, u) ∈ E_{N + N}(R)`
(`\label{thm:sct-ffg-reduced-bott-elem}`). -/
theorem reducedBottGL_mem_elementarySubgroup (R : Type u) [CommRing R] (N : ℕ)
    {A : GL (Fin N) R} (hA : A ∈ TauCeti.elementarySubgroup (Fin N) R) (u : GL (Fin 1) R) :
    reducedBottGL R N (A, u) ∈ TauCeti.elementarySubgroup (Fin (N + N)) R := by
  have hsplit : (A, u) = (A, (1 : GL (Fin 1) R)) * ((1 : GL (Fin N) R), u) := by ext <;> simp
  rw [hsplit, map_mul]
  refine mul_mem ?_ ?_
  · have hA1 : reducedBottGL R N (A, 1) =
        (finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, (1 : GL (Fin N) R))) := by
      rw [reducedBottGL_apply, map_one, inv_one, map_one, mul_one]; rfl
    rw [hA1, ← Equiv.map_reindexGL_elementarySubgroup (A := R) finSumFinEquiv]
    exact ⟨TauCeti.fromBlocksGL (A, 1),
      TauCeti.map_elementarySubgroup_le_elementarySubgroup ⟨A, hA, rfl⟩, rfl⟩
  · let s : GL (Fin N) R := Matrix.GeneralLinearGroup.scalar (Fin N) (GeneralLinearGroup.det u)
    have h1u : reducedBottGL R N (1, u) =
        (finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (s, s⁻¹)) := by
      rw [reducedBottGL_apply, one_mul, ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin N))]; rfl
    rw [h1u, ← Equiv.map_reindexGL_elementarySubgroup (A := R) finSumFinEquiv]
    exact ⟨TauCeti.fromBlocksGL (s, s⁻¹), TauCeti.fromBlocksGL_inv_mem_elementarySubgroup s, rfl⟩

/-- Signed Vandermonde integer coefficient in the reduced Bott Chern expansion:
`α(N, a, d) = ∑_{q=0}^d (-1)^q C(N, q) C(N - a, d - q)` (`\label{def:sct-ffg-bott-coeff}`). -/
@[expose] def reducedBottCoeff (N a d : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * (N.choose q : ℤ) * ((N - a).choose (d - q) : ℤ)

@[simp] theorem reducedBottCoeff_zero (N a : ℕ) : reducedBottCoeff N a 0 = 1 := by
  simp [reducedBottCoeff]

theorem reducedBottCoeff_one_of_le {N a : ℕ} (ha : a ≤ N) : reducedBottCoeff N a 1 = -(a : ℤ) := by
  simp only [reducedBottCoeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self,
    Nat.cast_one, mul_one, one_mul, neg_one_mul]
  omega

private theorem chernClass_const_neg {A : Type*} [CommRing A] (N : ℕ) (y : A) (q : ℕ) :
    AlgebraicTopology.chernClass (fun _ : Fin N ↦ -y) q =
      (-1 : A) ^ q * (N.choose q : A) * y ^ q := by
  have h := UniversalGlChern.chernClass_lineTwist (fun _ : Fin N ↦ (0 : A)) (-y) q
  simp only [zero_add] at h
  rw [h, Finset.sum_eq_single 0]
  · rw [AlgebraicTopology.chernClass_zero, Nat.sub_zero, Nat.sub_zero, mul_one,
      neg_eq_neg_one_mul, mul_pow]
    ring
  · intro b _ hb0
    have h0 : AlgebraicTopology.chernClass (fun _ : Fin N ↦ (0 : A)) b = 0 := by
      rw [AlgebraicTopology.chernClass_eq_sum_powersetCard]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega)
      exact Finset.prod_eq_zero hne.choose_spec rfl
    rw [h0, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hnot

/-- **Exact Reduced-Bott Chern Class Expansion**: in any commutative ring `A`, for any rank-`N`
Chern roots `x : Fin N → A`, line-bundle root `y : A`, and `k : ℕ`, the `(k + 1)`-st Chern class
of `(E ⊗ L) ⊕ (N · L⁻¹)` has exact leading `y¹`-term `-(k : A) * c_k(E) * y` (independent of `N`)
(`\label{thm:sct-ffg-chern-reduced-bott}`). -/
theorem chernClass_reducedBott_eq {A : Type*} [CommRing A] {N : ℕ} (x : Fin N → A) (y : A)
    (k : ℕ) :
    AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) (k + 1) =
      AlgebraicTopology.chernClass x (k + 1) - (k : A) * AlgebraicTopology.chernClass x k * y +
        ∑ d ∈ Finset.Icc 2 (k + 1),
          (reducedBottCoeff N (k + 1 - d) d : A) * AlgebraicTopology.chernClass x (k + 1 - d) *
            y ^ d := by
  have hpoly : AlgebraicTopology.totalChernPoly
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) =
      AlgebraicTopology.totalChernPoly (fun j : Fin N ↦ x j + y) *
        AlgebraicTopology.totalChernPoly (fun _ : Fin N ↦ -y) := by
    rw [AlgebraicTopology.totalChernPoly_def, AlgebraicTopology.totalChernPoly_def,
      AlgebraicTopology.totalChernPoly_def,
      ← Fintype.prod_equiv finSumFinEquiv
        (fun s : Fin N ⊕ Fin N ↦
          1 + Polynomial.C (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) s) *
            Polynomial.X)
        _ (fun s ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply]),
      Fintype.prod_sum_type]
    rfl
  have hcoeff : AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) (k + 1) =
      ∑ p ∈ Finset.antidiagonal (k + 1),
        AlgebraicTopology.chernClass (fun j : Fin N ↦ x j + y) p.1 *
          AlgebraicTopology.chernClass (fun _ : Fin N ↦ -y) p.2 := by
    rw [AlgebraicTopology.chernClass_def, hpoly, Polynomial.coeff_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [← AlgebraicTopology.chernClass_def, ← AlgebraicTopology.chernClass_def]
  have hexpand : AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) (k + 1) =
      ∑ d ∈ Finset.range (k + 2),
        (reducedBottCoeff N (k + 1 - d) d : A) * AlgebraicTopology.chernClass x (k + 1 - d) *
          y ^ d := by
    rw [hcoeff]
    have hL : ∑ p ∈ Finset.antidiagonal (k + 1),
          AlgebraicTopology.chernClass (fun j : Fin N ↦ x j + y) p.1 *
            AlgebraicTopology.chernClass (fun _ : Fin N ↦ -y) p.2 =
        ∑ q ∈ Finset.range (k + 2),
          ∑ a ∈ Finset.range (k + 1 - q + 1),
            ((N - a).choose (k + 1 - q - a) : A) * AlgebraicTopology.chernClass x a *
              y ^ (k + 1 - q - a) * ((-1 : A) ^ q * (N.choose q : A) * y ^ q) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ AlgebraicTopology.chernClass (fun l : Fin N ↦ x l + y) i *
          AlgebraicTopology.chernClass (fun _ : Fin N ↦ -y) j)]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqle : q ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hsub : k + 1 + 1 - 1 - q = k + 1 - q := by omega
      have hsub2 : k + 1 - (k + 1 - q) = q := by omega
      rw [hsub, hsub2, UniversalGlChern.chernClass_lineTwist x y (k + 1 - q),
        chernClass_const_neg N y q, Finset.sum_mul]
    rw [hL]
    let f : ℕ → ℕ → A := fun q a ↦
      if a + q ≤ k + 1 then
        (-1 : A) ^ q * (N.choose q : A) * ((N - a).choose (k + 1 - a - q) : A) *
          AlgebraicTopology.chernClass x a * y ^ (k + 1 - a)
      else 0
    have hL2 : ∑ q ∈ Finset.range (k + 2),
          ∑ a ∈ Finset.range (k + 1 - q + 1),
            ((N - a).choose (k + 1 - q - a) : A) * AlgebraicTopology.chernClass x a *
              y ^ (k + 1 - q - a) * ((-1 : A) ^ q * (N.choose q : A) * y ^ q) =
        ∑ q ∈ Finset.range (k + 2), ∑ a ∈ Finset.range (k + 2), f q a := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqle : q ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 - q + 1 ≤ k + 2))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haq : a + q ≤ k + 1 := by rw [Finset.mem_range] at ha; omega
        simp only [f, haq, ↓reduceIte]
        have hexp : y ^ (k + 1 - q - a) * y ^ q = y ^ (k + 1 - a) := by
          rw [← pow_add]; congr 1; omega
        have hsub : k + 1 - q - a = k + 1 - a - q := by omega
        rw [hsub] at hexp ⊢
        calc (-1 : A) ^ q * (N.choose q : A) * ((N - a).choose (k + 1 - a - q) : A) *
              AlgebraicTopology.chernClass x a * y ^ (k + 1 - a)
            = (-1 : A) ^ q * (N.choose q : A) * ((N - a).choose (k + 1 - a - q) : A) *
                AlgebraicTopology.chernClass x a * (y ^ (k + 1 - a - q) * y ^ q) := by rw [hexp]
          _ = ((N - a).choose (k + 1 - a - q) : A) * AlgebraicTopology.chernClass x a *
                y ^ (k + 1 - a - q) * ((-1 : A) ^ q * (N.choose q : A) * y ^ q) := by ring
      · intro a _ hnot
        have hgt : ¬ (a + q ≤ k + 1) := by rw [Finset.mem_range] at hnot; omega
        simp [f, hgt]
    rw [hL2, Finset.sum_comm, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdle : d ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hidx : k + 2 - 1 - d = k + 1 - d := by omega
    rw [hidx, reducedBottCoeff, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ k + 2))]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqle : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have haq : k + 1 - d + q ≤ k + 1 := by omega
      simp only [f, haq, ↓reduceIte, show k + 1 - (k + 1 - d) = d by omega, Int.cast_mul,
        Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    · intro q _ hnot
      have hgt : ¬ (k + 1 - d + q ≤ k + 1) := by rw [Finset.mem_range] at hnot; omega
      simp [f, hgt]
  rw [hexpand]
  have hsplit : Finset.range (k + 2) = insert 0 (insert 1 (Finset.Icc 2 (k + 1))) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.sub_zero, reducedBottCoeff_zero, Int.cast_one, one_mul, pow_zero, mul_one,
    Nat.add_sub_cancel, pow_one]
  have ht1 : (reducedBottCoeff N k 1 : A) * AlgebraicTopology.chernClass x k * y =
      -((k : A) * AlgebraicTopology.chernClass x k * y) := by
    by_cases hkN : k ≤ N
    · rw [reducedBottCoeff_one_of_le hkN]; push_cast; ring
    · rw [AlgebraicTopology.chernClass_eq_zero_of_card_lt x (by simpa using Nat.lt_of_not_ge hkN)]
      ring
  rw [ht1]; ring

/-- **Square-Zero Cartan–Bott Specialization**: whenever `y ^ 2 = 0` in `A`, for EVERY rank `N`
and EVERY `k : ℕ` (with ZERO vanishing hypothesis on lower Chern classes `c_1, …, c_{k-1}`),
`c_{k+1}((E ⊗ L) ⊕ (N · L⁻¹)) = c_{k+1}(E) - k · c_k(E) · y`
(`\label{thm:sct-ffg-chern-reduced-bott}`). -/
theorem chernClass_reducedBott_of_sq_zero {A : Type*} [CommRing A] {N : ℕ} (x : Fin N → A)
    {y : A} (hy : y ^ 2 = 0) (k : ℕ) :
    AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) (k + 1) =
      AlgebraicTopology.chernClass x (k + 1) - (k : A) * AlgebraicTopology.chernClass x k * y := by
  rw [chernClass_reducedBott_eq x y k]
  suffices h0 : ∑ d ∈ Finset.Icc 2 (k + 1),
      (reducedBottCoeff N (k + 1 - d) d : A) * AlgebraicTopology.chernClass x (k + 1 - d) *
        y ^ d = 0 by rw [h0, add_zero]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [show y ^ d = y ^ 2 * y ^ (d - 2) by rw [← pow_add, Nat.add_sub_cancel' hd2], hy, zero_mul,
    mul_zero]

/-- Torus reduced-Bott homomorphism `(Fin N → C) × (Fin 1 → C) →* (Fin (N + N) → C)`
(`\label{def:sct-ffg-gl-reduced-bott}`). -/
@[expose] def torusReducedBottHom (C : Type u) [CommGroup C] (N : ℕ) :
    (Fin N → C) × (Fin 1 → C) →* (Fin (N + N) → C) where
  toFun uv := Sum.elim (fun j : Fin N ↦ uv.1 j * uv.2 0) (fun _ : Fin N ↦ (uv.2 0)⁻¹) ∘
    finSumFinEquiv.symm
  map_one' := funext fun i ↦ by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases j <;> simp
  map_mul' _ _ := funext fun i ↦ by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.mul_apply, Prod.fst_mul,
      Prod.snd_mul]
    cases j <;> simp [mul_mul_mul_comm, mul_comm]

private theorem map_inv_of_mul_add {k C : Type u} [CommRing k] [CommGroup C]
    (t : groupCohomology (Rep.trivial k C k) 2)
    (hmul : groupCohomology.map (mulMonoidHom : C × C →* C) (𝟙 (Rep.trivial k (C × C) k)) 2 t =
      groupCohomology.map (MonoidHom.fst C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t +
      groupCohomology.map (MonoidHom.snd C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t) :
    let invH : C →* C :=
      { toFun := Inv.inv, map_one' := inv_one,
        map_mul' := fun a b ↦ by rw [_root_.mul_inv_rev, mul_comm] }
    groupCohomology.map invH (𝟙 (Rep.trivial k C k)) 2 t = -t := by
  intro invH
  let diagInv : C →* C × C := MonoidHom.prod (MonoidHom.id C) invH
  have h0 : (mulMonoidHom : C × C →* C).comp diagInv = (1 : PUnit →* C).comp (1 : C →* PUnit) :=
    MonoidHom.ext fun x ↦ mul_inv_cancel x
  have hzero : groupCohomology.map (1 : PUnit →* C) (𝟙 (Rep.trivial k PUnit k)) 2 t = 0 :=
    @Subsingleton.elim _ (subsingleton_groupCohomology_punit k 1) _ 0
  have hsum : t + groupCohomology.map invH (𝟙 (Rep.trivial k C k)) 2 t = 0 := by
    have h1 := congrArg (groupCohomology.map diagInv (𝟙 (Rep.trivial k C k)) 2) hmul
    rw [map_add, map_comp_id_trivial, map_comp_id_trivial, map_comp_id_trivial,
      map_congr_id_trivial h0, ← map_comp_id_trivial, hzero, map_zero] at h1
    have hfst : (MonoidHom.fst C C).comp diagInv = MonoidHom.id C := MonoidHom.ext fun _ ↦ rfl
    have hsnd : (MonoidHom.snd C C).comp diagInv = invH := MonoidHom.ext fun _ ↦ rfl
    rw [map_congr_id_trivial hfst, map_congr_id_trivial hsnd] at h1
    have hid : groupCohomology.map (MonoidHom.id C) (𝟙 (Rep.trivial k C k)) 2 t = t := by
      have h := congrArg (fun a : CohomologyRing k C ↦ a 2)
        (congrArg (fun f ↦ f (DirectSum.of _ 2 t)) (cohomologyRingMap_id (k := k) (G := C)))
      simpa only [AlgHom.id_apply, cohomologyRingMap_of, DirectSum.of_eq_same] using h
    rw [hid] at h1; exact h1.symm
  exact eq_neg_of_add_eq_zero_right hsum

/-- **Exact Reduced-Bott Chern Formula on Tori** (`\label{thm:sct-ffg-gl-reduced-bott}`):
in `evenCohomologySubalgebra k ((Fin N → C) × (Fin 1 → C))`, pulling `c_{d+1}` back along
`torusReducedBottHom C N` gives `pr₁^*(c_{d+1}) - d · pr₁^*(c_d) · pr₂^*(c_1) + O(pr₂^*(c_1)^2)`. -/
theorem torusChernClass_reducedBott {k C : Type u} [CommRing k] [CommGroup C]
    (t : groupCohomology (Rep.trivial k C k) 2)
    (hmul : groupCohomology.map (mulMonoidHom : C × C →* C) (𝟙 (Rep.trivial k (C × C) k)) 2 t =
      groupCohomology.map (MonoidHom.fst C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t +
      groupCohomology.map (MonoidHom.snd C C) (𝟙 (Rep.trivial k (C × C) k)) 2 t)
    (N d : ℕ) :
    let pr₁ := evenCohomologyRingMap k (Fin N → C) (MonoidHom.fst (Fin N → C) (Fin 1 → C))
    let pr₂ := evenCohomologyRingMap k (Fin 1 → C) (MonoidHom.snd (Fin N → C) (Fin 1 → C))
    let c₂ : evenCohomologySubalgebra k ((Fin N → C) × (Fin 1 → C)) :=
      pr₂ (evenOf k (Fin 1 → C) 1 (torusChernClass t 1 1))
    evenCohomologyRingMap k (Fin (N + N) → C) (torusReducedBottHom C N)
        (evenOf k (Fin (N + N) → C) (d + 1) (torusChernClass t (N + N) (d + 1))) =
      pr₁ (evenOf k (Fin N → C) (d + 1) (torusChernClass t N (d + 1))) -
        (d : evenCohomologySubalgebra k ((Fin N → C) × (Fin 1 → C))) *
          pr₁ (evenOf k (Fin N → C) d (torusChernClass t N d)) * c₂ +
        ∑ q ∈ Finset.Icc 2 (d + 1),
          (reducedBottCoeff N (d + 1 - q) q :
              evenCohomologySubalgebra k ((Fin N → C) × (Fin 1 → C))) *
            pr₁ (evenOf k (Fin N → C) (d + 1 - q) (torusChernClass t N (d + 1 - q))) *
            c₂ ^ q := by
  intro pr₁ pr₂ c₂
  let G := (Fin N → C) × (Fin 1 → C)
  let x : Fin N → evenCohomologySubalgebra k G := fun j ↦
    pr₁ (evenOf k (Fin N → C) 1 (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
      (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t))
  let y : evenCohomologySubalgebra k G :=
    pr₂ (evenOf k (Fin 1 → C) 1 (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) 0)
      (𝟙 (Rep.trivial k (Fin 1 → C) k)) 2 t))
  have hc₂ : c₂ = y := by
    dsimp only [c₂, y]; congr 2; rw [torusChernClass_one, Fin.sum_univ_one]
  have hL : evenCohomologyRingMap k (Fin (N + N) → C) (torusReducedBottHom C N)
        (evenOf k (Fin (N + N) → C) (d + 1) (torusChernClass t (N + N) (d + 1))) =
      AlgebraicTopology.chernClass
        (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm)
        (d + 1) := by
    have hAlgL :
        (evenCohomologyRingMap k (Fin (N + N) → C) (torusReducedBottHom C N)).comp
          (torusEvenPolyHom t (N + N)) =
        MvPolynomial.aeval (R := k)
          (Sum.elim (fun j : Fin N ↦ x j + y) (fun _ : Fin N ↦ -y) ∘ finSumFinEquiv.symm) := by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, torusEvenPolyHom_X, MvPolynomial.aeval_X]
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      simp only [Function.comp_apply, finSumFinEquiv.symm_apply_apply, evenCohomologyRingMap_evenOf]
      cases s with
      | inl j =>
        simp only [Sum.elim_inl, x, y, pr₁, pr₂, evenCohomologyRingMap_evenOf]
        apply Subtype.ext
        change DirectSum.of _ 2 _ = DirectSum.of _ 2 _ + DirectSum.of _ 2 _
        rw [← map_add]; congr 1
        let p : G →* C × C := MonoidHom.prod
          ((Pi.evalMonoidHom (fun _ ↦ C) j).comp (MonoidHom.fst (Fin N → C) (Fin 1 → C)))
          ((Pi.evalMonoidHom (fun _ ↦ C) 0).comp (MonoidHom.snd (Fin N → C) (Fin 1 → C)))
        have hsq : (Pi.evalMonoidHom (fun _ ↦ C) (finSumFinEquiv (Sum.inl j))).comp
              (torusReducedBottHom C N) = (mulMonoidHom : C × C →* C).comp p :=
          MonoidHom.ext fun _ ↦ by simp [torusReducedBottHom, p]
        rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial, hmul, map_add,
          map_comp_id_trivial, map_comp_id_trivial, map_comp_id_trivial, map_comp_id_trivial]
        rfl
      | inr j =>
        simp only [Sum.elim_inr, y, pr₂, evenCohomologyRingMap_evenOf]
        apply Subtype.ext
        change DirectSum.of _ 2 _ = -(DirectSum.of _ 2 _)
        rw [← map_neg]; congr 1
        let invH : C →* C :=
          { toFun := Inv.inv, map_one' := inv_one,
            map_mul' := fun a b ↦ by rw [_root_.mul_inv_rev, mul_comm] }
        have hsq : (Pi.evalMonoidHom (fun _ ↦ C) (finSumFinEquiv (Sum.inr j))).comp
              (torusReducedBottHom C N) =
            invH.comp ((Pi.evalMonoidHom (fun _ ↦ C) 0).comp
              (MonoidHom.snd (Fin N → C) (Fin 1 → C))) :=
          MonoidHom.ext fun _ ↦ by
            simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
              torusReducedBottHom, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
              Equiv.symm_apply_apply, Sum.elim_inr, invH]
            rfl
        rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial,
          map_inv_of_mul_add t hmul, map_neg, map_comp_id_trivial]
    rw [evenOf_torusChernClass, ← AlgHom.comp_apply, hAlgL,
      ← AlgebraicTopology.chernClass_eq_aeval_esymm]
  have hAlgX : pr₁.comp (torusEvenPolyHom t N) = MvPolynomial.aeval (R := k) x := by
    apply MvPolynomial.algHom_ext; intro j
    rw [AlgHom.comp_apply, torusEvenPolyHom_X, MvPolynomial.aeval_X]
  have hx (j : ℕ) : pr₁ (evenOf k (Fin N → C) j (torusChernClass t N j)) =
      AlgebraicTopology.chernClass x j := by
    rw [evenOf_torusChernClass, ← AlgHom.comp_apply, hAlgX,
      ← AlgebraicTopology.chernClass_eq_aeval_esymm]
  rw [hL, hc₂, chernClass_reducedBott_eq x y d]
  simp only [hx]

/-- **Finite-Field `GL_N(Fq)` Cohomological Cartan–Bott Formula**: for every finite field `Fq`,
odd prime `r ≠ 2`, `1 ≤ m`, primitive `r^m`-th root `ζ : Fqˣ`, rank `N` with `N + N < r`, and
`k : ℕ`, pulling `glChernClass (N + N) (k + 1)` back along `reducedBottGL Fq N` yields
`pr₁^*(c_{k+1}) - k · pr₁^*(c_k) · pr₂^*(c_1) + O(pr₂^*(c_1)^2)` in
`evenCohomologySubalgebra (ZMod (r^m)) (GL_N(Fq) × GL_1(Fq))`
(`\label{thm:sct-ffg-gl-reduced-bott}`). -/
theorem glChernClass_reducedBott {r m : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hm : 1 ≤ m)
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = r ^ m)
    {N : ℕ} (hNr : N + N < r) (k : ℕ) :
    let pr₁ := evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fq)
      (MonoidHom.fst (GL (Fin N) Fq) (GL (Fin 1) Fq))
    let pr₂ := evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin 1) Fq)
      (MonoidHom.snd (GL (Fin N) Fq) (GL (Fin 1) Fq))
    let c₂ : evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fq × GL (Fin 1) Fq) :=
      pr₂ (evenOf (ZMod (r ^ m)) (GL (Fin 1) Fq) 1
        (glChernClass hr2 hm ζ hζ 1 (Fact.out : r.Prime).one_lt 1))
    evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin (N + N)) Fq) (reducedBottGL Fq N)
        (evenOf (ZMod (r ^ m)) (GL (Fin (N + N)) Fq) (k + 1)
          (glChernClass hr2 hm ζ hζ (N + N) hNr (k + 1))) =
      pr₁ (evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) (k + 1)
          (glChernClass hr2 hm ζ hζ N (by omega) (k + 1))) -
        (k : evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fq × GL (Fin 1) Fq)) *
          pr₁ (evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) k
            (glChernClass hr2 hm ζ hζ N (by omega) k)) * c₂ +
        ∑ d ∈ Finset.Icc 2 (k + 1),
          (reducedBottCoeff N (k + 1 - d) d :
              evenCohomologySubalgebra (ZMod (r ^ m)) (GL (Fin N) Fq × GL (Fin 1) Fq)) *
            pr₁ (evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) (k + 1 - d)
              (glChernClass hr2 hm ζ hζ N (by omega) (k + 1 - d))) *
            c₂ ^ d := by
  classical
  intro pr₁ pr₂ c₂
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  have hdvd : r ∣ Fintype.card Fq - 1 := by
    have h1 : r ^ m ∣ Fintype.card Fqˣ := by rw [← hζ]; exact orderOf_dvd_card
    rw [Fintype.card_units] at h1; exact dvd_trans (dvd_pow_self r (by omega)) h1
  let ιProd := MonoidHom.prodMap (diagonalTorusHom Fq N) (diagonalTorusHom Fq 1)
  have hinj : Function.Injective
      (evenCohomologyRingMap (ZMod (r ^ m)) (GL (Fin N) Fq × GL (Fin 1) Fq) ιProd) := by
    intro a b hab
    apply Subtype.ext; ext j
    apply glProdTorusDetection_injective hr2 hdvd (isUnit_zmod_pow_of_coprime hm)
      (by omega : N < r) hr.one_lt j
    have h1 := congrArg (fun z : evenCohomologySubalgebra (ZMod (r ^ m)) _ ↦ z.1 j) hab
    have hcomp : ∀ z : CohomologyRing (ZMod (r ^ m)) (GL (Fin N) Fq × GL (Fin 1) Fq),
        (cohomologyRingMap (k := ZMod (r ^ m)) ιProd z) j =
          groupCohomology.map ιProd
            (𝟙 (Rep.trivial (ZMod (r ^ m)) ((Fin N → Fqˣ) × (Fin 1 → Fqˣ)) (ZMod (r ^ m))))
            j (z j) := fun z ↦ by
      conv_lhs => rw [← DirectSum.sum_support_of z]
      rw [map_sum]
      have hsum : ∀ (s : Finset ℕ)
          (f : ℕ → CohomologyRing (ZMod (r ^ m)) ((Fin N → Fqˣ) × (Fin 1 → Fqˣ))),
          (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => simp [Finset.sum_insert hx, ih]
      rw [hsum]
      by_cases hj : j ∈ z.support
      · rw [Finset.sum_eq_single j]
        · rw [cohomologyRingMap_of, DirectSum.of_eq_same]
        · intro i _ hne; rw [cohomologyRingMap_of]; exact DirectSum.of_eq_of_ne _ _ _ hne.symm
        · intro hm'; exact absurd hj hm'
      · rw [Finset.sum_eq_zero, (DFinsupp.notMem_support_iff).mp hj, map_zero]
        intro i hi; rw [cohomologyRingMap_of]
        exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (h ▸ hi)
    change (cohomologyRingMap (k := ZMod (r ^ m)) ιProd a.1) j =
      (cohomologyRingMap (k := ZMod (r ^ m)) ιProd b.1) j at h1
    rwa [hcomp, hcomp] at h1
  apply hinj
  have hmul : groupCohomology.map (mulMonoidHom : Fqˣ × Fqˣ →* Fqˣ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fqˣ × Fqˣ) (ZMod (r ^ m)))) 2 (canonicalGenTwo ζ hζ) =
      groupCohomology.map (MonoidHom.fst Fqˣ Fqˣ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fqˣ × Fqˣ) (ZMod (r ^ m)))) 2 (canonicalGenTwo ζ hζ) +
      groupCohomology.map (MonoidHom.snd Fqˣ Fqˣ)
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fqˣ × Fqˣ) (ZMod (r ^ m)))) 2 (canonicalGenTwo ζ hζ) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
    obtain ⟨u, hu⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ hζ g hg
    rw [hu, map_smul, map_smul, map_smul, map_mul_cyclicGenTwo g hg, smul_add]
  have hsq : (reducedBottGL Fq N).comp ιProd =
      (diagonalTorusHom Fq (N + N)).comp (torusReducedBottHom Fqˣ N) :=
    MonoidHom.ext fun ⟨u, v⟩ ↦ reducedBottGL_diagonalTorusHom Fq N u v
  have hL : evenCohomologyRingMap (ZMod (r ^ m)) _ ιProd
        (evenCohomologyRingMap (ZMod (r ^ m)) _ (reducedBottGL Fq N)
          (evenOf (ZMod (r ^ m)) (GL (Fin (N + N)) Fq) (k + 1)
            (glChernClass hr2 hm ζ hζ (N + N) hNr (k + 1)))) =
      evenCohomologyRingMap (ZMod (r ^ m)) (Fin (N + N) → Fqˣ) (torusReducedBottHom Fqˣ N)
        (evenOf (ZMod (r ^ m)) (Fin (N + N) → Fqˣ) (k + 1)
          (torusChernClass (canonicalGenTwo ζ hζ) (N + N) (k + 1))) := by
    rw [← AlgHom.comp_apply, ← evenCohomologyRingMap_comp, hsq, evenCohomologyRingMap_comp,
      AlgHom.comp_apply, evenCohomologyRingMap_evenOf, res_diagonalTorusHom_glChernClass]
  have hpr1 (j : ℕ) : evenCohomologyRingMap (ZMod (r ^ m)) _ ιProd
        (pr₁ (evenOf (ZMod (r ^ m)) (GL (Fin N) Fq) j
          (glChernClass hr2 hm ζ hζ N (by omega) j))) =
      evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fqˣ)
        (MonoidHom.fst (Fin N → Fqˣ) (Fin 1 → Fqˣ))
        (evenOf (ZMod (r ^ m)) (Fin N → Fqˣ) j (torusChernClass (canonicalGenTwo ζ hζ) N j)) := by
    have h1 : (MonoidHom.fst (GL (Fin N) Fq) (GL (Fin 1) Fq)).comp ιProd =
        (diagonalTorusHom Fq N).comp (MonoidHom.fst (Fin N → Fqˣ) (Fin 1 → Fqˣ)) :=
      MonoidHom.ext fun _ ↦ rfl
    dsimp only [pr₁]
    rw [← AlgHom.comp_apply, ← evenCohomologyRingMap_comp, h1, evenCohomologyRingMap_comp,
      AlgHom.comp_apply, evenCohomologyRingMap_evenOf, res_diagonalTorusHom_glChernClass]
  have hpr2 : evenCohomologyRingMap (ZMod (r ^ m)) _ ιProd c₂ =
      evenCohomologyRingMap (ZMod (r ^ m)) (Fin 1 → Fqˣ)
        (MonoidHom.snd (Fin N → Fqˣ) (Fin 1 → Fqˣ))
        (evenOf (ZMod (r ^ m)) (Fin 1 → Fqˣ) 1 (torusChernClass (canonicalGenTwo ζ hζ) 1 1)) := by
    have h2 : (MonoidHom.snd (GL (Fin N) Fq) (GL (Fin 1) Fq)).comp ιProd =
        (diagonalTorusHom Fq 1).comp (MonoidHom.snd (Fin N → Fqˣ) (Fin 1 → Fqˣ)) :=
      MonoidHom.ext fun _ ↦ rfl
    dsimp only [c₂, pr₂]
    rw [← AlgHom.comp_apply, ← evenCohomologyRingMap_comp, h2, evenCohomologyRingMap_comp,
      AlgHom.comp_apply, evenCohomologyRingMap_evenOf, res_diagonalTorusHom_glChernClass]
  rw [hL, map_add, map_sub, map_mul, map_mul, map_natCast, map_sum, hpr1, hpr1, hpr2]
  simp only [map_mul, map_intCast, map_pow, hpr1, hpr2]
  exact torusChernClass_reducedBott (canonicalGenTwo ζ hζ) hmul N k

end ReducedBottChern

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern
