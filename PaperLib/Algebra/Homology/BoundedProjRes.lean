/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Bounded Projective Resolutions and Splitting Homotopies

This module defines universe-polymorphic bounded projective `R`-resolutions
`PaperLib.Algebra.Homology.BoundedProjRes R M bound` of an `R`-module `M`, together with
monotonicity in the degree bound, equivalence transport, and the construction of a contracting
homotopy for any exact resolution whose terms and target module are projective over a base ring.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.Homology.BoundedProjRes`: bounded projective `R`-resolution of `M` vanishing
  above homological degree `bound`.
* `PaperLib.Algebra.Homology.BoundedProjRes.mono`: weakening the upper homological degree bound.
* `PaperLib.Algebra.Homology.BoundedProjRes.mapEquiv`: transport along an `R`-linear equivalence.

## Main results

* `PaperLib.Algebra.Homology.BoundedProjRes.εC_comp_dC_zero`,
  `PaperLib.Algebra.Homology.BoundedProjRes.dC_comp_dC`: chain-complex relations.
* `PaperLib.Algebra.Homology.exists_split_of_shortExact`: splitting of a short exact sequence with
  projective quotient.
* `PaperLib.Algebra.Homology.exists_contractingHomotopy_of_projective`: existence of a
  `k`-linear contracting homotopy for an exact resolution of a `k`-projective module by
  `k`-projective terms.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  DOI `10.1007/978-1-4684-9327-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, DOI `10.1017/CBO9781139644136`.
-/

public section

namespace PaperLib.Algebra.Homology

universe u v w

open LinearMap (comp_apply comp_assoc id_comp comp_id range ker mem_range mem_ker mem_range_self)

/-- Bounded projective `R`-resolution of an `R`-module `M` vanishing above homological degree
`bound`. -/
structure BoundedProjRes (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (bound : ℕ) : Type (max u v + 1) where
  /-- Degree-`n` module in the resolution. -/
  C : ℕ → Type (max u v)
  /-- Additive commutative group structure on `C n`. -/
  [instAdd : ∀ n, AddCommGroup (C n)]
  /-- `R`-module structure on `C n`. -/
  [instMod : ∀ n, Module R (C n)]
  /-- Projectivity of `C n` over `R`. -/
  [instProj : ∀ n, Module.Projective R (C n)]
  /-- Differential `d_n : C_{n+1} → C_n`. -/
  dC : ∀ n, C (n + 1) →ₗ[R] C n
  /-- Augmentation `ε : C_0 → M`. -/
  εC : C 0 →ₗ[R] M
  /-- Surjectivity of `ε`. -/
  hεC_surj : Function.Surjective εC
  /-- Exactness at degree `0`. -/
  hexC0 : LinearMap.range (dC 0) = LinearMap.ker εC
  /-- Exactness in positive degrees. -/
  hexCs : ∀ n, LinearMap.range (dC (n + 1)) = LinearMap.ker (dC n)
  /-- Vanishing above degree `bound`. -/
  hSub : ∀ n, bound < n → Subsingleton (C n)

namespace BoundedProjRes

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Additive commutative group structure on the `n`-th term `r.C n` of a `BoundedProjRes`. -/
instance instAddCommGroup {b : ℕ} (r : BoundedProjRes R M b) (n : ℕ) :
    AddCommGroup (r.C n) :=
  r.instAdd n

/-- `R`-module structure on the `n`-th term `r.C n` of a `BoundedProjRes`. -/
instance instModule {b : ℕ} (r : BoundedProjRes R M b) (n : ℕ) :
    Module R (r.C n) :=
  r.instMod n

/-- Projectivity of the `n`-th term `r.C n` of a `BoundedProjRes`. -/
instance instProjective {b : ℕ} (r : BoundedProjRes R M b) (n : ℕ) :
    Module.Projective R (r.C n) :=
  r.instProj n

/-- Augmentation vanishes on the image of `dC 0`. -/
@[simp] theorem εC_dC_zero {b : ℕ} (r : BoundedProjRes R M b) (x : r.C 1) :
    r.εC (r.dC 0 x) = 0 :=
  mem_ker.mp (r.hexC0 ▸ mem_range_self (r.dC 0) x)

/-- Augmentation vanishes on the image of `dC 0` as a linear map composition. -/
theorem εC_comp_dC_zero {b : ℕ} (r : BoundedProjRes R M b) :
    r.εC.comp (r.dC 0) = 0 :=
  LinearMap.ext r.εC_dC_zero

/-- Adjacent differentials compose to zero on elements. -/
@[simp] theorem dC_dC_apply {b : ℕ} (r : BoundedProjRes R M b) (n : ℕ) (x : r.C (n + 2)) :
    r.dC n (r.dC (n + 1) x) = 0 :=
  mem_ker.mp (r.hexCs n ▸ mem_range_self (r.dC (n + 1)) x)

/-- Adjacent differentials compose to zero. -/
theorem dC_comp_dC {b : ℕ} (r : BoundedProjRes R M b) (n : ℕ) :
    (r.dC n).comp (r.dC (n + 1)) = 0 :=
  LinearMap.ext (r.dC_dC_apply n)

/-- Increasing the upper homological degree bound preserves `BoundedProjRes`. -/
@[expose] def mono {b b' : ℕ} (hbb' : b ≤ b') (r : BoundedProjRes R M b) :
    BoundedProjRes R M b' where
  C := r.C
  instAdd := r.instAdd
  instMod := r.instMod
  instProj := r.instProj
  dC := r.dC
  εC := r.εC
  hεC_surj := r.hεC_surj
  hexC0 := r.hexC0
  hexCs := r.hexCs
  hSub n hn := r.hSub n (lt_of_le_of_lt hbb' hn)

/-- Transport a `BoundedProjRes` along an `R`-linear equivalence on the augmented module. -/
@[expose] def mapEquiv {N : Type v} [AddCommGroup N] [Module R N] {b : ℕ}
    (e : M ≃ₗ[R] N) (r : BoundedProjRes R M b) : BoundedProjRes R N b where
  C := r.C
  instAdd := r.instAdd
  instMod := r.instMod
  instProj := r.instProj
  dC := r.dC
  εC := e.toLinearMap.comp r.εC
  hεC_surj y :=
    let ⟨x, hx⟩ := r.hεC_surj (e.symm y)
    ⟨x, by simp [hx]⟩
  hexC0 := by
    rw [r.hexC0, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective)]
  hexCs := r.hexCs
  hSub := r.hSub

end BoundedProjRes

/-- Every short exact sequence of `R`-modules with a projective quotient splits. -/
theorem exists_split_of_shortExact {R : Type u} {K X P : Type*} [Ring R]
    [AddCommGroup K] [Module R K] [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (j : K →ₗ[R] X) (q : X →ₗ[R] P) (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : range j = ker q) :
    ∃ (r : X →ₗ[R] K) (s : P →ₗ[R] X),
      r.comp j = .id ∧ q.comp s = .id ∧ j.comp r + s.comp q = .id := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let r : X →ₗ[R] K := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp <|
    (LinearMap.id - s.comp q).codRestrict (range j) fun x ↦ by
      rw [hex, mem_ker, LinearMap.sub_apply, LinearMap.id_apply, comp_apply,
        map_sub, ← comp_apply, hs, LinearMap.id_apply, sub_self]
  have hjr (x : X) : j (r x) = x - s (q x) := by
    change (LinearEquiv.ofInjective j hj ((LinearEquiv.ofInjective j hj).symm _)).1 = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨r, s, LinearMap.ext fun k ↦ hj ?_, hs, LinearMap.ext fun x ↦ by simp [hjr]⟩
  have hqj : q (j k) = 0 := mem_ker.mp (hex ▸ mem_range_self j k)
  rw [comp_apply, LinearMap.id_apply, hjr, hqj, map_zero, sub_zero]

private structure SyzSplit (k : Type u) [Ring k] (C : ℕ → Type v)
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] (T : ∀ n, Submodule k (C n))
    (n : ℕ) where
  Z : Type v
  [instAddZ : AddCommGroup Z]
  [instModZ : Module k Z]
  [instProjZ : Module.Projective k Z]
  incl : Z →ₗ[k] C n
  incl_inj : Function.Injective incl
  incl_range : range incl = T n
  ret : C n →ₗ[k] Z
  ret_incl : ret.comp incl = .id

private instance instAddSyzSplit {k : Type u} [Ring k] {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] {T : ∀ n, Submodule k (C n)}
    {n : ℕ} (z : SyzSplit k C T n) : AddCommGroup z.Z := z.instAddZ

private instance instModSyzSplit {k : Type u} [Ring k] {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] {T : ∀ n, Submodule k (C n)}
    {n : ℕ} (z : SyzSplit k C T n) : Module k z.Z := z.instModZ

private instance instProjSyzSplit {k : Type u} [Ring k] {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] {T : ∀ n, Submodule k (C n)}
    {n : ℕ} (z : SyzSplit k C T n) : Module.Projective k z.Z := z.instProjZ

private noncomputable def syzSplitStep {k : Type u} [Ring k] {C : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] [∀ n, Module.Projective k (C n)]
    (d : ∀ n, C (n + 1) →ₗ[k] C n) (T : ∀ n, Submodule k (C n))
    (hT : ∀ n, range (d n) = T n) (hT_succ : ∀ n, T (n + 1) = ker (d n))
    (n : ℕ) (cur : SyzSplit k C T n) :
    Σ' (nxt : SyzSplit k C T (n + 1)) (sn : C n →ₗ[k] C (n + 1)),
      (d n).comp sn = cur.incl.comp cur.ret ∧
      nxt.incl.comp nxt.ret + sn.comp (d n) = .id := by
  classical
  let d' : C (n + 1) →ₗ[k] cur.Z :=
    (LinearEquiv.ofInjective cur.incl cur.incl_inj).symm.toLinearMap.comp
      ((d n).codRestrict (range cur.incl) fun x ↦
        cur.incl_range.trans (hT n).symm ▸ mem_range_self (d n) x)
  have hd'_eq (x : C (n + 1)) : cur.incl (d' x) = d n x := by
    change ((LinearEquiv.ofInjective cur.incl cur.incl_inj)
      ((LinearEquiv.ofInjective cur.incl cur.incl_inj).symm _)).1 = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hd'_surj : Function.Surjective d' := fun z ↦ by
    obtain ⟨x, hx⟩ := (cur.incl_range.trans (hT n).symm).symm ▸ mem_range_self cur.incl z
    exact ⟨x, cur.incl_inj ((hd'_eq x).trans hx)⟩
  have hker_d' : range (ker (d n)).subtype = ker d' := by
    rw [Submodule.range_subtype]
    ext x; simp [mem_ker, ← cur.incl_inj.eq_iff, hd'_eq]
  have hsplit := exists_split_of_shortExact (ker (d n)).subtype d'
    (Submodule.subtype_injective _) hd'_surj hker_d'
  let r' : C (n + 1) →ₗ[k] ker (d n) := Classical.choose hsplit
  have hspec' := Classical.choose_spec hsplit
  let σZ : cur.Z →ₗ[k] C (n + 1) := Classical.choose hspec'
  have hσZ : r'.comp (ker (d n)).subtype = .id ∧ d'.comp σZ = .id ∧
      (ker (d n)).subtype.comp r' + σZ.comp d' = .id := Classical.choose_spec hspec'
  have hZ'_proj : Module.Projective k (ker (d n)) :=
    Module.Projective.of_split (ker (d n)).subtype r' hσZ.1
  let nxt : SyzSplit k C T (n + 1) :=
    { Z := ker (d n)
      incl := (ker (d n)).subtype
      incl_inj := Submodule.subtype_injective _
      incl_range := by rw [Submodule.range_subtype, hT_succ n]
      ret := r'
      ret_incl := hσZ.1 }
  let sn : C n →ₗ[k] C (n + 1) := σZ.comp cur.ret
  refine ⟨nxt, sn, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · change d n (σZ (cur.ret x)) = cur.incl (cur.ret x)
    rw [← hd'_eq, ← comp_apply (f := d'), hσZ.2.1, LinearMap.id_apply]
  · have hret_d : cur.ret (d n y) = d' y := by
      rw [← hd'_eq, ← comp_apply (f := cur.ret), cur.ret_incl, LinearMap.id_apply]
    change nxt.incl (nxt.ret y) + σZ (cur.ret (d n y)) = y
    rw [hret_d]
    exact LinearMap.congr_fun hσZ.2.2 y

/-- Any exact augmented chain complex of projective `k`-modules resolving a projective `k`-module
`M` admits a `k`-linear contracting homotopy `(η, s)`. -/
theorem exists_contractingHomotopy_of_projective {k : Type u} {M : Type w} [Ring k]
    [AddCommGroup M] [Module k M] [Module.Projective k M]
    {C : ℕ → Type v} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    [∀ n, Module.Projective k (C n)]
    (d : ∀ n, C (n + 1) →ₗ[k] C n) (ε : C 0 →ₗ[k] M)
    (hε_surj : Function.Surjective ε) (hex0 : range (d 0) = ker ε)
    (hex : ∀ n, range (d (n + 1)) = ker (d n)) :
    ∃ (η : M →ₗ[k] C 0) (s : ∀ n, C n →ₗ[k] C (n + 1)),
      ε.comp η = .id ∧
      (d 0).comp (s 0) + η.comp ε = .id ∧
      (∀ n, (d (n + 1)).comp (s (n + 1)) + (s n).comp (d n) = .id) ∧
      ε.comp (d 0) = 0 := by
  classical
  let T : ∀ n, Submodule k (C n)
    | 0 => ker ε
    | n + 1 => ker (d n)
  have hT : ∀ n, range (d n) = T n
    | 0 => hex0
    | n + 1 => hex n
  have hT_succ : ∀ n, T (n + 1) = ker (d n) := fun _ ↦ rfl
  have hsplit0 := exists_split_of_shortExact (ker ε).subtype ε (Submodule.subtype_injective _)
    hε_surj (Submodule.range_subtype _)
  let r0 : C 0 →ₗ[k] ker ε := Classical.choose hsplit0
  have hspec0 := Classical.choose_spec hsplit0
  let η : M →ₗ[k] C 0 := Classical.choose hspec0
  have hη : r0.comp (ker ε).subtype = .id ∧ ε.comp η = .id ∧
      (ker ε).subtype.comp r0 + η.comp ε = .id := Classical.choose_spec hspec0
  have hZ0_proj : Module.Projective k (ker ε) :=
    Module.Projective.of_split (ker ε).subtype r0 hη.1
  let base : SyzSplit k C T 0 :=
    { Z := ker ε
      incl := (ker ε).subtype
      incl_inj := Submodule.subtype_injective _
      incl_range := Submodule.range_subtype _
      ret := r0
      ret_incl := hη.1 }
  let recNode : ∀ n : ℕ, SyzSplit k C T n :=
    Nat.rec base (fun n cur ↦ (syzSplitStep d T hT hT_succ n cur).1)
  let s : ∀ n : ℕ, C n →ₗ[k] C (n + 1) :=
    fun n ↦ (syzSplitStep d T hT hT_succ n (recNode n)).2.1
  refine ⟨η, s, hη.2.1, ?_, ?_, ?_⟩
  · have hs0 := (syzSplitStep d T hT hT_succ 0 (recNode 0)).2.2.1
    change (d 0).comp (s 0) = base.incl.comp base.ret at hs0
    rw [hs0]; exact hη.2.2
  · intro n
    have hsn1 := (syzSplitStep d T hT hT_succ (n + 1) (recNode (n + 1))).2.2.1
    have hsn := (syzSplitStep d T hT hT_succ n (recNode n)).2.2.2
    change (d (n + 1)).comp (s (n + 1)) = (recNode (n + 1)).incl.comp (recNode (n + 1)).ret at hsn1
    change (recNode (n + 1)).incl.comp (recNode (n + 1)).ret + (s n).comp (d n) = .id at hsn
    rw [hsn1]; exact hsn
  · exact LinearMap.ext fun x ↦ by
      rw [comp_apply, LinearMap.zero_apply]
      exact mem_ker.mp (hex0 ▸ mem_range_self (d 0) x)

section Witness

private def witnessC : ℕ → Type
  | 0 => ℤ
  | _ + 1 => PUnit

private instance instWitnessAdd (n : ℕ) : AddCommGroup (witnessC n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

private instance instWitnessMod (n : ℕ) : Module ℤ (witnessC n) :=
  match n with
  | 0 => inferInstanceAs (Module ℤ ℤ)
  | _ + 1 => inferInstanceAs (Module ℤ PUnit)

private instance instWitnessProj (n : ℕ) : Module.Projective ℤ (witnessC n) :=
  match n with
  | 0 => inferInstanceAs (Module.Projective ℤ ℤ)
  | n + 1 =>
    let e : (Fin 0 → ℤ) ≃ₗ[ℤ] witnessC (n + 1) :=
      LinearEquiv.ofBijective (0 : (Fin 0 → ℤ) →ₗ[ℤ] PUnit)
        ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨0, rfl⟩⟩
    Module.Projective.of_equiv e

example : Nonempty (BoundedProjRes ℤ ℤ 0) :=
  ⟨{ C := witnessC
     instAdd := instWitnessAdd
     instMod := instWitnessMod
     instProj := instWitnessProj
     dC := fun _ ↦ 0
     εC := (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
     hεC_surj := Function.surjective_id
     hexC0 := by
       rw [LinearMap.range_zero]
       symm
       exact LinearMap.ker_id
     hexCs := fun n ↦ by
       rw [LinearMap.range_zero]
       symm; rw [Submodule.eq_bot_iff]
       intro x _
       exact (inferInstanceAs (Subsingleton PUnit) : Subsingleton (witnessC (n + 1))).elim x 0
     hSub := fun n hn ↦ by
       match n, hn with
       | _ + 1, _ => exact inferInstanceAs (Subsingleton PUnit) }⟩

end Witness

end PaperLib.Algebra.Homology
