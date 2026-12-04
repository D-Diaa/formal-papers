/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence
public import PaperLib.Algebra.Lie.CompactRealForm
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Exterior Algebras on `SU(N)` and `Sym⁰_N(ℝ)` in the Stable Range

Building on `PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence`, this module proves
the Cartan–Koszul–Chevalley exterior algebra theorems for `SU(N)`-invariant alternating forms on
$\mathfrak{p}_{\mathbb{C}}(N) \cong \mathfrak{su}(N)$ and `SO(N)`-invariant alternating forms on
$\mathfrak{p}_{\mathbb{R}}(N) = \mathrm{Sym}^0_N(\mathbb{R})$ throughout the stable range $q < N$
(H. Cartan, *Colloque de Topologie*, Bruxelles, 1950, 15–27; A. Borel, *Ann. Sci. Éc. Norm. Supér.*
(4) **7** (1974), 235–272, §§7–11):

1. **Canonical Basis for Odd-Generated Homogeneous Exterior Slices**: `OddGenIndex` and
   `oddGenHomogeneousSubmoduleBasis`, constructing an explicit `Module.Basis` of
   `oddGenHomogeneousSubmodule K W n` for any weight-graded generator family `W`.
2. **Finite-Rank and Stable Weight Spaces**: `unitaryWeightSpace`, `stableComplexWeightSpace`,
   `orthogWeightSpace`, `stableRealWeightSpace`, and exact `Finset` index bijections for $q < N$.
3. **Cartan–Koszul–Chevalley Exterior Isomorphisms ($q < N$)**: `hermCartanEquivSu`,
   `suInvSubmodule`, `unitaryInvBasis`, `orthogInvBasis`, `unitaryInvEquivExterior`,
   `suInvEquivExterior`, `unitaryInvEquivStableExterior`, `orthogInvEquivExterior`, and
   `orthogInvEquivStableExterior`.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
open PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator DirectSum

namespace PaperLib.Algebra.KTheory.BorelRegulator.InvariantExteriorBasis

/-! ### 1. Canonical Basis of `oddGenHomogeneousSubmodule K W n` -/

/-- `Finset` index type of degree-`n` exterior monomials over an odd-weight generator basis family
`κ : { m : ℕ // 2 ≤ m } → Type*` (`\label{def:br-ieb-oddgen-basis}`). -/
@[expose] def OddGenIndex (κ : { m : ℕ // 2 ≤ m } → Type*) (n : ℕ) : Type _ :=
  { s : Finset (Σ m : { m : ℕ // 2 ≤ m }, κ m) // (∑ x ∈ s, (2 * x.1.1 - 1)) = n }

theorem dfinsupp_basis_apply_eq_lof {K : Type*} [CommRing K] {W : ℕ → Type*}
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {κ : { m : ℕ // 2 ≤ m } → Type*}
    (bW : ∀ m : { m : ℕ // 2 ≤ m }, Module.Basis (κ m) K (W m.1))
    (x : Σ m : { m : ℕ // 2 ≤ m }, κ m) :
    (DFinsupp.basis bW :
        Module.Basis (Σ m : { m : ℕ // 2 ≤ m }, κ m) K (OddGeneratorSpace W)) x =
      DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) x.1 (bW x.1 x.2) := by
  classical
  apply (DFinsupp.basis bW).repr.injective
  ext ⟨m, k⟩
  rw [Module.Basis.repr_self]
  change (Finsupp.single x (1 : K)) ⟨m, k⟩ =
    (bW m).repr ((DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) x.1 (bW x.1 x.2)) m) k
  by_cases hm : x.1 = m
  · cases x with | mk m₀ k₀ =>
    dsimp only at hm; subst hm
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same, Module.Basis.repr_self,
      Finsupp.single_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), map_zero,
      Finsupp.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h : ⟨m, k⟩ = x ↦ hm (congrArg Sigma.fst h).symm)

/-- **Canonical Basis of `oddGenHomogeneousSubmodule K W n`**: given a basis `bW m` of each weight
space `W m` ($m \ge 2$), the exterior monomials indexed by `OddGenIndex κ n` form a `K`-basis of
`oddGenHomogeneousSubmodule K W n` (`\label{thm:br-ieb-oddgen-basis}`). -/
@[expose] def oddGenHomogeneousSubmoduleBasis (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {κ : { m : ℕ // 2 ≤ m } → Type*}
    (bW : ∀ m : { m : ℕ // 2 ≤ m }, Module.Basis (κ m) K (W m.1)) (n : ℕ) :
    Module.Basis (OddGenIndex κ n) K (oddGenHomogeneousSubmodule K W n) := by
  classical
  let _ : LinearOrder (Σ m : { m : ℕ // 2 ≤ m }, κ m) := linearOrderOfSTO WellOrderingRel
  let bGen : Module.Basis (Σ m : { m : ℕ // 2 ≤ m }, κ m) K (OddGeneratorSpace W) :=
    DFinsupp.basis bW
  let B : Module.Basis (Finset (Σ m : { m : ℕ // 2 ≤ m }, κ m)) K
      (ExteriorAlgebra K (OddGeneratorSpace W)) := bGen.ExteriorAlgebra
  have hmem : ∀ s : OddGenIndex κ n, B s.1 ∈ oddGenHomogeneousSubmodule K W n := by
    intro ⟨s, hs⟩
    rw [oddGenHomogeneousSubmodule_def]
    refine Submodule.subset_span ?_
    let e : Fin s.card ↪o (Σ m : { m : ℕ // 2 ≤ m }, κ m) := s.orderEmbOfFin rfl
    refine ⟨s.card, fun i ↦ (e i).1, fun i ↦ bW (e i).1 (e i).2, ?_, ?_⟩
    · have himg : Finset.univ.image (fun i : Fin s.card ↦ e i) = s := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s rfl i, fun hx ↦ by
          have hmem' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact hmem'⟩
      calc ∑ i : Fin s.card, (2 * (e i).1.1 - 1)
          = ∑ x ∈ Finset.univ.image (fun i : Fin s.card ↦ e i), (2 * x.1.1 - 1) :=
            (Finset.sum_image (f := fun x : Σ m : { m // 2 ≤ m }, κ m ↦ 2 * x.1.1 - 1)
              (g := fun i : Fin s.card ↦ e i) (fun _ _ _ _ h ↦ e.injective h)).symm
        _ = ∑ x ∈ s, (2 * x.1.1 - 1) := by rw [himg]
        _ = n := hs
    · have hB : B s = ExteriorAlgebra.ιMulti K s.card (bGen ∘ e) := by
        change bGen.ExteriorAlgebra s = _
        rw [ExteriorAlgebra.basis_apply_ofCard bGen rfl, ExteriorAlgebra.ιMulti_family]
        rfl
      rw [hB]; congr 1; funext i
      exact (dfinsupp_basis_apply_eq_lof bW (e i)).symm
  let vec : OddGenIndex κ n → oddGenHomogeneousSubmodule K W n := fun s ↦ ⟨B s.1, hmem s⟩
  have hli : LinearIndependent K vec := by
    have hcomp : LinearIndependent K (fun s : OddGenIndex κ n ↦ B s.1) :=
      B.linearIndependent.comp Subtype.val Subtype.val_injective
    exact LinearIndependent.of_comp (oddGenHomogeneousSubmodule K W n).subtype hcomp
  have hspan : ⊤ ≤ Submodule.span K (Set.range vec) := by
    intro z _
    have hspan_ambient : oddGenHomogeneousSubmodule K W n ≤
        Submodule.span K (Set.range fun s : OddGenIndex κ n ↦ B s.1) := by
      rw [oddGenHomogeneousSubmodule_def, Submodule.span_le]
      rintro _ ⟨r, ms, ws, hsum, rfl⟩
      have hexp : ∀ (t : ℕ) (ht : t ≤ r)
          (us : ∀ i : Fin r, W (ms i).1),
          (∀ i : Fin r, t ≤ i.1 → ∃ k : κ (ms i), us i = bW (ms i) k) →
          ExteriorAlgebra.ιMulti K r
            (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i)) ∈
            Submodule.span K (Set.range fun s : OddGenIndex κ n ↦ B s.1) := by
        intro t; induction t with
        | zero =>
          intro _ us hus
          choose ks hks using fun i ↦ hus i (Nat.zero_le _)
          let f : Fin r → (Σ m : { m : ℕ // 2 ≤ m }, κ m) := fun i ↦ ⟨ms i, ks i⟩
          have hf_eq : (fun i : Fin r ↦
              DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i)) = bGen ∘ f :=
            funext fun i ↦ by rw [hks i]; exact (dfinsupp_basis_apply_eq_lof bW ⟨ms i, ks i⟩).symm
          rw [hf_eq]
          by_cases hinj : Function.Injective f
          · let s : Finset (Σ m : { m : ℕ // 2 ≤ m }, κ m) := Finset.univ.image f
            have hcard : s.card = r := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            have hsum_s : ∑ x ∈ s, (2 * x.1.1 - 1) = n := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]; exact hsum
            let e : Fin r ↪o (Σ m : { m : ℕ // 2 ≤ m }, κ m) := s.orderEmbOfFin hcard
            have hmem_e : ∀ i : Fin r, f i ∈ Set.range e := fun i ↦ by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
            have hmem_f : ∀ j : Fin r, e j ∈ Set.range f := fun j ↦ by
              have h1 := Finset.orderEmbOfFin_mem s hcard j
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
              exact ⟨i, hi⟩
            choose g hg using hmem_e
            choose gInv hgInv using hmem_f
            let σ : Equiv.Perm (Fin r) :=
              { toFun := g
                invFun := gInv
                left_inv := fun i ↦ hinj ((hgInv (g i)).trans (hg i))
                right_inv := fun j ↦ e.injective ((hg (gInv j)).trans (hgInv j)) }
            have hcomp : bGen ∘ f = (bGen ∘ e) ∘ σ := funext fun i ↦ congrArg bGen (hg i).symm
            have hB : B s = ExteriorAlgebra.ιMulti K r (bGen ∘ e) := by
              change bGen.ExteriorAlgebra s = _
              rw [ExteriorAlgebra.basis_apply_ofCard bGen hcard, ExteriorAlgebra.ιMulti_family]
              rfl
            rw [hcomp, AlternatingMap.map_perm, ← hB, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hsum_s⟩, rfl⟩)
          · unfold Function.Injective at hinj; push Not at hinj
            obtain ⟨i₁, i₂, hfeq, hne⟩ := hinj
            rw [AlternatingMap.map_eq_zero_of_eq (ExteriorAlgebra.ιMulti K r) (bGen ∘ f)
              (congrArg bGen hfeq) hne]
            exact Submodule.zero_mem _
        | succ t ih =>
          intro ht us hus
          let i₀ : Fin r := ⟨t, ht⟩
          have hrepr : us i₀ =
              ∑ k ∈ ((bW (ms i₀)).repr (us i₀)).support,
                ((bW (ms i₀)).repr (us i₀) k) • bW (ms i₀) k := by
            have h := (bW (ms i₀)).linearCombination_repr (us i₀)
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
            exact h.symm
          have hsum_eq : ExteriorAlgebra.ιMulti K r
              (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i)) =
              ∑ k ∈ ((bW (ms i₀)).repr (us i₀)).support,
                ((bW (ms i₀)).repr (us i₀) k) •
                  ExteriorAlgebra.ιMulti K r
                    (Function.update
                      (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i))
                      i₀ (DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i₀)
                        (bW (ms i₀) k))) := by
            conv_lhs =>
              rw [← Function.update_eq_self i₀
                (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i)),
                hrepr, map_sum, AlternatingMap.map_update_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, AlternatingMap.map_update_smul]
          rw [hsum_eq]
          refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
          let us' : ∀ i : Fin r, W (ms i).1 := fun i ↦
            if h : i = i₀ then h ▸ bW (ms i₀) k else us i
          have hus'_eq : Function.update
              (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us i))
              i₀ (DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i₀) (bW (ms i₀) k)) =
              fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (us' i) := by
            funext i; by_cases h : i = i₀
            · subst h; simp [us']
            · simp [us', h]
          rw [hus'_eq]
          refine ih (Nat.le_of_succ_le ht) us' fun i hi ↦ ?_
          by_cases h : i = i₀
          · subst h; exact ⟨k, by simp [us']⟩
          · have hne : i.1 ≠ t := fun heq ↦ h (Fin.ext heq)
            simpa [us', h] using hus i (by omega)
      exact hexp r le_rfl ws (fun i hi ↦ False.elim (by omega))
    have hz_mem := hspan_ambient z.2
    have hmap : (Submodule.span K (Set.range vec)).map
        (oddGenHomogeneousSubmodule K W n).subtype =
        Submodule.span K (Set.range fun s : OddGenIndex κ n ↦ B s.1) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Submodule.mem_map] at hz_mem
    obtain ⟨w, hw, hweq⟩ := hz_mem
    rwa [show z = w from Subtype.ext hweq.symm]
  exact Module.Basis.mk hli hspan

/-! ### 2. Finite-Rank and Stable Weight Spaces for `SL_N(ℂ)` and `SL_N(ℝ)` -/

/-- Finite-rank unitary primitive generator index at weight `m` ($2 \le m \le N$)
(`\label{def:br-ieb-weights}`). -/
@[expose] def UnitaryWeightIdx (N : ℕ) (m : { m : ℕ // 2 ≤ m }) : Type :=
  { _u : Unit // m.1 ≤ N }

/-- Stable complex `SL_∞(ℂ)` primitive generator index at weight `m` ($m \ge 2$)
(`\label{def:br-ieb-weights}`). -/
@[expose] def StableComplexWeightIdx (_m : { m : ℕ // 2 ≤ m }) : Type := Unit

/-- Finite-rank orthogonal primitive generator index at weight `m` ($m$ odd, $2m - 1 \le N$)
(`\label{def:br-ieb-weights}`). -/
@[expose] def OrthogWeightIdx (N : ℕ) (m : { m : ℕ // 2 ≤ m }) : Type :=
  { _u : Unit // Odd m.1 ∧ 2 * m.1 - 1 ≤ N }

/-- Stable real `SL_∞(ℝ)` primitive generator index at weight `m` ($m$ odd, $m \ge 3$)
(`\label{def:br-ieb-weights}`). -/
@[expose] def StableRealWeightIdx (m : { m : ℕ // 2 ≤ m }) : Type :=
  { _u : Unit // Odd m.1 }

/-- Finite-rank unitary weight space $\mathrm{Prim}_{2m-1}(\mathrm{SU}(N))$
(`\label{def:br-ieb-weights}`). -/
@[expose] def unitaryWeightSpace (N m : ℕ) : Type :=
  { _u : Unit // 2 ≤ m ∧ m ≤ N } → ℝ

/-- Stable complex weight space $\mathrm{Prim}_{2m-1}(\mathrm{SL}_\infty(\mathbb{C}))$
(`\label{def:br-ieb-weights}`). -/
@[expose] def stableComplexWeightSpace (m : ℕ) : Type :=
  { _u : Unit // 2 ≤ m } → ℝ

/-- Finite-rank orthogonal weight space $\mathrm{Prim}_{2m-1}(\mathrm{SU}(N)/\mathrm{SO}(N))$
(`\label{def:br-ieb-weights}`). -/
@[expose] def orthogWeightSpace (N m : ℕ) : Type :=
  { _u : Unit // 2 ≤ m ∧ Odd m ∧ 2 * m - 1 ≤ N } → ℝ

/-- Stable real weight space $\mathrm{Prim}_{2m-1}(\mathrm{SL}_\infty(\mathbb{R}))$
(`\label{def:br-ieb-weights}`). -/
@[expose] def stableRealWeightSpace (m : ℕ) : Type :=
  { _u : Unit // 2 ≤ m ∧ Odd m } → ℝ

instance instAddCommGroupUnitaryWeightSpace (N m : ℕ) :
    AddCommGroup (unitaryWeightSpace N m) :=
  inferInstanceAs (AddCommGroup ({ _u : Unit // 2 ≤ m ∧ m ≤ N } → ℝ))

instance instModuleUnitaryWeightSpace (N m : ℕ) : Module ℝ (unitaryWeightSpace N m) :=
  inferInstanceAs (Module ℝ ({ _u : Unit // 2 ≤ m ∧ m ≤ N } → ℝ))

instance instAddCommGroupStableComplexWeightSpace (m : ℕ) :
    AddCommGroup (stableComplexWeightSpace m) :=
  inferInstanceAs (AddCommGroup ({ _u : Unit // 2 ≤ m } → ℝ))

instance instModuleStableComplexWeightSpace (m : ℕ) : Module ℝ (stableComplexWeightSpace m) :=
  inferInstanceAs (Module ℝ ({ _u : Unit // 2 ≤ m } → ℝ))

instance instAddCommGroupOrthogWeightSpace (N m : ℕ) :
    AddCommGroup (orthogWeightSpace N m) :=
  inferInstanceAs (AddCommGroup ({ _u : Unit // 2 ≤ m ∧ Odd m ∧ 2 * m - 1 ≤ N } → ℝ))

instance instModuleOrthogWeightSpace (N m : ℕ) : Module ℝ (orthogWeightSpace N m) :=
  inferInstanceAs (Module ℝ ({ _u : Unit // 2 ≤ m ∧ Odd m ∧ 2 * m - 1 ≤ N } → ℝ))

instance instAddCommGroupStableRealWeightSpace (m : ℕ) :
    AddCommGroup (stableRealWeightSpace m) :=
  inferInstanceAs (AddCommGroup ({ _u : Unit // 2 ≤ m ∧ Odd m } → ℝ))

instance instModuleStableRealWeightSpace (m : ℕ) : Module ℝ (stableRealWeightSpace m) :=
  inferInstanceAs (Module ℝ ({ _u : Unit // 2 ≤ m ∧ Odd m } → ℝ))

/-- Canonical `ℝ`-basis of `unitaryWeightSpace N m.1` (`\label{def:br-ieb-weights}`). -/
@[expose] def unitaryWeightBasis (N : ℕ) (m : { m : ℕ // 2 ≤ m }) :
    Module.Basis (UnitaryWeightIdx N m) ℝ (unitaryWeightSpace N m.1) :=
  (Pi.basisFun ℝ { _u : Unit // 2 ≤ m.1 ∧ m.1 ≤ N }).reindex
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun y ↦ ⟨y.1, m.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `ℝ`-basis of `stableComplexWeightSpace m.1` (`\label{def:br-ieb-weights}`). -/
@[expose] def stableComplexWeightBasis (m : { m : ℕ // 2 ≤ m }) :
    Module.Basis (StableComplexWeightIdx m) ℝ (stableComplexWeightSpace m.1) :=
  (Pi.basisFun ℝ { _u : Unit // 2 ≤ m.1 }).reindex
    ⟨fun x ↦ x.1, fun y ↦ ⟨y, m.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `ℝ`-basis of `orthogWeightSpace N m.1` (`\label{def:br-ieb-weights}`). -/
@[expose] def orthogWeightBasis (N : ℕ) (m : { m : ℕ // 2 ≤ m }) :
    Module.Basis (OrthogWeightIdx N m) ℝ (orthogWeightSpace N m.1) :=
  (Pi.basisFun ℝ { _u : Unit // 2 ≤ m.1 ∧ Odd m.1 ∧ 2 * m.1 - 1 ≤ N }).reindex
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun y ↦ ⟨y.1, m.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `ℝ`-basis of `stableRealWeightSpace m.1` (`\label{def:br-ieb-weights}`). -/
@[expose] def stableRealWeightBasis (m : { m : ℕ // 2 ≤ m }) :
    Module.Basis (StableRealWeightIdx m) ℝ (stableRealWeightSpace m.1) :=
  (Pi.basisFun ℝ { _u : Unit // 2 ≤ m.1 ∧ Odd m.1 }).reindex
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun y ↦ ⟨y.1, m.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Bijection `UnitaryWedgeIndex N q ≃ OddGenIndex (UnitaryWeightIdx N) q`
(`\label{lem:br-ieb-idx}`). -/
@[expose] def unitaryWedgeIndexEquiv (N q : ℕ) :
    UnitaryWedgeIndex N q ≃ OddGenIndex (UnitaryWeightIdx N) q := by
  classical
  refine
    { toFun := fun ⟨S, hS, hsum⟩ ↦
        ⟨S.attach.image (fun j ↦ ⟨⟨j.1, (hS j.1 j.2).1⟩, ⟨(), (hS j.1 j.2).2⟩⟩), ?_⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨s.image (fun x ↦ x.1.1), fun j hj ↦ ?_, ?_⟩
      left_inv := fun ⟨S, hS, hsum⟩ ↦ ?_
      right_inv := fun ⟨s, hs⟩ ↦ ?_ }
  · rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))]
    rw [Finset.sum_attach S (fun j ↦ 2 * j - 1)]; exact hsum
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨x.1.2, x.2.2⟩
  · rw [Finset.sum_image (fun x _ y _ h ↦ by
      cases x with | mk mx ux =>
      cases y with | mk my uy =>
      dsimp only at h
      have hmeq : mx = my := Subtype.ext h
      subst hmeq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)))]
    exact hs
  · apply Subtype.ext; ext j
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha,
      fun hj ↦ ⟨⟨⟨j, (hS j hj).1⟩, ⟨(), (hS j hj).2⟩⟩, ⟨j, hj, rfl⟩, rfl⟩⟩
  · apply Subtype.ext; ext ⟨⟨j, hj⟩, ⟨u, hle⟩⟩
    cases u; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨x, hxs, hxa⟩, hEq⟩
      have h1 : x.1.1 = j := hxa.trans (congrArg (fun z ↦ z.1.1) hEq)
      cases x with | mk mx ux =>
      cases ux with | mk u' hu' =>
      cases u'
      have hmeq : mx = ⟨j, hj⟩ := Subtype.ext h1
      subst hmeq; exact hxs
    · intro hmem
      exact ⟨j, ⟨⟨⟨j, hj⟩, ⟨(), hle⟩⟩, hmem, rfl⟩, rfl⟩

/-- Stable bijection `UnitaryWedgeIndex N q ≃ OddGenIndex StableComplexWeightIdx q` for $q < N$
(`\label{lem:br-ieb-idx}`). -/
@[expose] def unitaryWedgeIndexEquivStable {N q : ℕ} (hq : q < N) :
    UnitaryWedgeIndex N q ≃ OddGenIndex StableComplexWeightIdx q := by
  classical
  refine
    { toFun := fun ⟨S, hS, hsum⟩ ↦
        ⟨S.attach.image (fun j ↦ ⟨⟨j.1, (hS j.1 j.2).1⟩, ()⟩), ?_⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨s.image (fun x ↦ x.1.1), fun j hj ↦ ?_, ?_⟩
      left_inv := fun ⟨S, hS, hsum⟩ ↦ ?_
      right_inv := fun ⟨s, hs⟩ ↦ ?_ }
  · rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))]
    rw [Finset.sum_attach S (fun j ↦ 2 * j - 1)]; exact hsum
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    have hle : 2 * x.1.1 - 1 ≤ ∑ y ∈ s, (2 * y.1.1 - 1) :=
      Finset.single_le_sum (f := fun y : Σ m : { m // 2 ≤ m }, StableComplexWeightIdx m ↦
        2 * y.1.1 - 1) (fun _ _ ↦ Nat.zero_le _) hx
    have h2 := x.1.2
    exact ⟨h2, by omega⟩
  · rw [Finset.sum_image (fun x _ y _ h ↦ by
      cases x with | mk mx ux =>
      cases y with | mk my uy =>
      cases ux; cases uy
      dsimp only at h
      have hmeq : mx = my := Subtype.ext h
      subst hmeq; rfl)]
    exact hs
  · apply Subtype.ext; ext j
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha,
      fun hj ↦ ⟨⟨⟨j, (hS j hj).1⟩, ()⟩, ⟨j, hj, rfl⟩, rfl⟩⟩
  · apply Subtype.ext; ext ⟨⟨j, hj⟩, u⟩
    cases u; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨x, hxs, hxa⟩, hEq⟩
      have h1 : x.1.1 = j := hxa.trans (congrArg (fun z ↦ z.1.1) hEq)
      cases x with | mk mx ux =>
      cases ux
      have hmeq : mx = ⟨j, hj⟩ := Subtype.ext h1
      subst hmeq; exact hxs
    · intro hmem
      exact ⟨j, ⟨⟨⟨j, hj⟩, ()⟩, hmem, rfl⟩, rfl⟩

/-- Bijection `OrthogWedgeIndex N q ≃ OddGenIndex (OrthogWeightIdx N) q`
(`\label{lem:br-ieb-idx}`). -/
@[expose] def orthogWedgeIndexEquiv (N q : ℕ) :
    OrthogWedgeIndex N q ≃ OddGenIndex (OrthogWeightIdx N) q := by
  classical
  have hsig : ∀ {a b : { m : ℕ // 2 ≤ m }} (h : a = b) (u : OrthogWeightIdx N a)
      (v : OrthogWeightIdx N b), (⟨a, u⟩ : Σ m, OrthogWeightIdx N m) = ⟨b, v⟩ := by
    rintro a _ rfl ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩; rfl
  refine
    { toFun := fun ⟨S, hS, hsum⟩ ↦
        ⟨S.attach.image (fun m ↦ ⟨⟨2 * m.1 + 1, by have := (hS m.1 m.2).1; omega⟩,
          ⟨(), ⟨m.1, rfl⟩, by dsimp only; have := (hS m.1 m.2).2; omega⟩⟩), ?_⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨s.image (fun x ↦ (x.1.1 - 1) / 2), fun m hm ↦ ?_, ?_⟩
      left_inv := fun ⟨S, hS, hsum⟩ ↦ ?_
      right_inv := fun ⟨s, hs⟩ ↦ ?_ }
  · rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
      have := congrArg (fun x ↦ x.1.1) h; dsimp at this; omega))]
    rw [← hsum, ← Finset.sum_attach S (fun m ↦ 4 * m + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp; omega
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨k, hk⟩ := x.2.2.1
    have h2 := x.1.2; have hN := x.2.2.2
    exact ⟨by omega, by omega⟩
  · rw [Finset.sum_image (fun x _ y _ h ↦ by
      cases x with | mk mx ux =>
      cases y with | mk my uy =>
      obtain ⟨kx, hkx⟩ := ux.2.1; obtain ⟨ky, hky⟩ := uy.2.1
      dsimp only at h
      exact hsig (Subtype.ext (by omega)) ux uy)]
    rw [← hs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨k, hk⟩ := x.2.2.1; have := x.1.2; omega
  · apply Subtype.ext; ext m
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, hEq⟩
      have : k = m := by dsimp at hEq; omega
      rwa [← this]
    · intro hm
      exact ⟨⟨⟨2 * m + 1, by have := (hS m hm).1; omega⟩,
        ⟨(), ⟨m, rfl⟩, by dsimp only; have := (hS m hm).2; omega⟩⟩, ⟨m, hm, rfl⟩, by dsimp; omega⟩
  · apply Subtype.ext; ext ⟨⟨j, hj⟩, ⟨u, hodd, hle⟩⟩
    cases u; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨m, ⟨x, hxs, hxm⟩, hEq⟩
      obtain ⟨kx, hkx⟩ := x.2.2.1; obtain ⟨kj, hkj⟩ := hodd
      have h1 : 2 * m + 1 = j := congrArg (fun z ↦ z.1.1) hEq
      cases x with | mk mx ux =>
      cases ux with | mk u' hu' =>
      cases u'
      dsimp only at hxm hkx hkj
      have hmeq : mx = ⟨j, hj⟩ := Subtype.ext (by dsimp only; omega)
      subst hmeq; exact hxs
    · intro hmem
      obtain ⟨k, hk⟩ := hodd; dsimp only at hk
      refine ⟨k, ⟨⟨⟨j, hj⟩, ⟨(), ⟨k, hk⟩, hle⟩⟩, hmem, by dsimp; omega⟩, ?_⟩
      exact hsig (Subtype.ext (by dsimp; omega)) _ _

/-- Stable bijection `OrthogWedgeIndex N q ≃ OddGenIndex StableRealWeightIdx q` for $q < N$
(`\label{lem:br-ieb-idx}`). -/
@[expose] def orthogWedgeIndexEquivStable {N q : ℕ} (hq : q < N) :
    OrthogWedgeIndex N q ≃ OddGenIndex StableRealWeightIdx q := by
  classical
  have hsig : ∀ {a b : { m : ℕ // 2 ≤ m }} (h : a = b) (u : StableRealWeightIdx a)
      (v : StableRealWeightIdx b), (⟨a, u⟩ : Σ m, StableRealWeightIdx m) = ⟨b, v⟩ := by
    rintro a _ rfl ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩; rfl
  refine
    { toFun := fun ⟨S, hS, hsum⟩ ↦
        ⟨S.attach.image (fun m ↦ ⟨⟨2 * m.1 + 1, by have := (hS m.1 m.2).1; omega⟩,
          ⟨(), ⟨m.1, rfl⟩⟩⟩), ?_⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨s.image (fun x ↦ (x.1.1 - 1) / 2), fun m hm ↦ ?_, ?_⟩
      left_inv := fun ⟨S, hS, hsum⟩ ↦ ?_
      right_inv := fun ⟨s, hs⟩ ↦ ?_ }
  · rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
      have := congrArg (fun x ↦ x.1.1) h; dsimp at this; omega))]
    rw [← hsum, ← Finset.sum_attach S (fun m ↦ 4 * m + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp; omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨k, hk⟩ := x.2.2
    have hle : 2 * x.1.1 - 1 ≤ ∑ y ∈ s, (2 * y.1.1 - 1) :=
      Finset.single_le_sum (f := fun y : Σ m : { m // 2 ≤ m }, StableRealWeightIdx m ↦
        2 * y.1.1 - 1) (fun _ _ ↦ Nat.zero_le _) hx
    have h2 := x.1.2
    exact ⟨by omega, by omega⟩
  · rw [Finset.sum_image (fun x _ y _ h ↦ by
      cases x with | mk mx ux =>
      cases y with | mk my uy =>
      obtain ⟨kx, hkx⟩ := ux.2; obtain ⟨ky, hky⟩ := uy.2
      dsimp only at h
      exact hsig (Subtype.ext (by omega)) ux uy)]
    rw [← hs]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨k, hk⟩ := x.2.2; have := x.1.2; omega
  · apply Subtype.ext; ext m
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, hEq⟩
      have : k = m := by dsimp at hEq; omega
      rwa [← this]
    · intro hm
      exact ⟨⟨⟨2 * m + 1, by have := (hS m hm).1; omega⟩, ⟨(), ⟨m, rfl⟩⟩⟩, ⟨m, hm, rfl⟩,
        by dsimp; omega⟩
  · apply Subtype.ext; ext ⟨⟨j, hj⟩, ⟨u, hodd⟩⟩
    cases u; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨m, ⟨x, hxs, hxm⟩, hEq⟩
      obtain ⟨kx, hkx⟩ := x.2.2; obtain ⟨kj, hkj⟩ := hodd
      have h1 : 2 * m + 1 = j := congrArg (fun z ↦ z.1.1) hEq
      cases x with | mk mx ux =>
      cases ux with | mk u' hu' =>
      cases u'
      dsimp only at hxm hkx hkj
      have hmeq : mx = ⟨j, hj⟩ := Subtype.ext (by dsimp only; omega)
      subst hmeq; exact hxs
    · intro hmem
      obtain ⟨k, hk⟩ := hodd; dsimp only at hk
      refine ⟨k, ⟨⟨⟨j, hj⟩, ⟨(), ⟨k, hk⟩⟩⟩, hmem, by dsimp; omega⟩, ?_⟩
      exact hsig (Subtype.ext (by dsimp; omega)) _ _

/-! ### 3. Cartan–Koszul–Chevalley Exterior Algebra Isomorphisms ($q < N$) -/

/-- Adjoint conjugation $X \mapsto U X U^{\mathsf{H}}$ of `U ∈ SU(N)` on `LieAlgebra.Unitary.su`
(`\label{def:br-ieb-su}`). -/
@[expose] def suAdjointConj {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    LieAlgebra.Unitary.su (Fin N) →ₗ[ℝ] LieAlgebra.Unitary.su (Fin N) where
  toFun X :=
    ⟨U.1 * X.1 * U.1ᴴ, LieAlgebra.Unitary.mem_su.mpr ⟨by
      have hX := (LieAlgebra.Unitary.mem_su.mp X.2).1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc], by
      have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul,
        (LieAlgebra.Unitary.mem_su.mp X.2).2]⟩⟩
  map_add' X Y := Subtype.ext <| by
    change U.1 * (X.1 + Y.1) * U.1ᴴ = U.1 * X.1 * U.1ᴴ + U.1 * Y.1 * U.1ᴴ
    rw [mul_add, add_mul]
  map_smul' c X := Subtype.ext <| by
    change U.1 * (c • X.1) * U.1ᴴ = c • (U.1 * X.1 * U.1ᴴ)
    rw [mul_smul_comm, smul_mul_assoc]

@[simp] theorem coe_suAdjointConj {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : LieAlgebra.Unitary.su (Fin N)) :
    (suAdjointConj U X : Matrix (Fin N) (Fin N) ℂ) = U.1 * X.1 * U.1ᴴ := rfl

/-- The $\mathbb{R}$-submodule $(\bigwedge^q \mathfrak{su}(N)^*)^{\mathrm{SU}(N)}$ of
$\mathrm{SU}(N)$-invariant alternating $q$-forms on $\mathfrak{su}(N)$
(`\label{def:br-ieb-su}`). -/
@[expose] def suInvSubmodule (N q : ℕ) :
    Submodule ℝ (LieAlgebra.Unitary.su (Fin N) [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := { ω | ∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
    ω.compLinearMap (suAdjointConj U) = ω }
  zero_mem' _ := AlternatingMap.ext fun _ ↦ rfl
  add_mem' {ω η} hω hη U := by rw [AlternatingMap.add_compLinearMap, hω U, hη U]
  smul_mem' c {ω} hω U := by
    ext v; exact congrArg (c • ·) (AlternatingMap.congr_fun (hω U) v)

/-- `SU(N)`-equivariant $\mathbb{R}$-linear isomorphism $X \mapsto i X$ from `hermCartanSpace N`
to `LieAlgebra.Unitary.su (Fin N)` (`\label{def:br-ieb-su}`). -/
@[expose] def hermCartanEquivSu (N : ℕ) :
    hermCartanSpace N ≃ₗ[ℝ] LieAlgebra.Unitary.su (Fin N) where
  toFun X :=
    ⟨Complex.I • X.1, LieAlgebra.Unitary.mem_su.mpr ⟨by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, X.2.1.eq, neg_smul], by
      rw [Matrix.trace_smul, X.2.2, smul_zero]⟩⟩
  invFun Y :=
    ⟨(-Complex.I) • Y.1, ⟨by
      change ((-Complex.I) • Y.1)ᴴ = (-Complex.I) • Y.1
      rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        (LieAlgebra.Unitary.mem_su.mp Y.2).1, smul_neg, neg_smul], by
      rw [Matrix.trace_smul, (LieAlgebra.Unitary.mem_su.mp Y.2).2, smul_zero]⟩⟩
  left_inv X := Subtype.ext <| by
    change (-Complex.I) • (Complex.I • X.1) = X.1
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  right_inv Y := Subtype.ext <| by
    change Complex.I • ((-Complex.I) • Y.1) = Y.1
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  map_add' X Y := Subtype.ext (smul_add Complex.I X.1 Y.1)
  map_smul' c X := Subtype.ext (smul_comm Complex.I c X.1)

theorem hermCartanEquivSu_conj {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : hermCartanSpace N) :
    hermCartanEquivSu N (unitaryCartanConj U X) = suAdjointConj U (hermCartanEquivSu N X) := by
  apply Subtype.ext
  change Complex.I • (U.1 * X.1 * U.1ᴴ) = U.1 * (Complex.I • X.1) * U.1ᴴ
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Canonical $\mathbb{R}$-linear equivalence
`unitaryInvSubmodule N q ≃ₗ[ℝ] suInvSubmodule N q` (`\label{def:br-ieb-su}`). -/
@[expose] def unitaryInvEquivSuInv (N q : ℕ) :
    unitaryInvSubmodule N q ≃ₗ[ℝ] suInvSubmodule N q where
  toFun ω :=
    ⟨ω.1.compLinearMap (hermCartanEquivSu N).symm.toLinearMap, fun U ↦ by
      ext v
      have hcomm : ∀ i, (hermCartanEquivSu N).symm (suAdjointConj U (v i)) =
          unitaryCartanConj U ((hermCartanEquivSu N).symm (v i)) := fun i ↦ by
        apply (hermCartanEquivSu N).injective
        rw [(hermCartanEquivSu N).apply_symm_apply, hermCartanEquivSu_conj,
          (hermCartanEquivSu N).apply_symm_apply]
      simpa [hcomm] using
        AlternatingMap.congr_fun (ω.2 U) (fun i ↦ (hermCartanEquivSu N).symm (v i))⟩
  invFun η :=
    ⟨η.1.compLinearMap (hermCartanEquivSu N).toLinearMap, fun U ↦ by
      ext v
      have hcomm : ∀ i, hermCartanEquivSu N (unitaryCartanConj U (v i)) =
          suAdjointConj U (hermCartanEquivSu N (v i)) := fun i ↦ hermCartanEquivSu_conj U (v i)
      simpa [hcomm] using AlternatingMap.congr_fun (η.2 U) (fun i ↦ hermCartanEquivSu N (v i))⟩
  left_inv ω := Subtype.ext <| AlternatingMap.ext fun v ↦ by
    simp [AlternatingMap.compLinearMap_apply]
  right_inv η := Subtype.ext <| AlternatingMap.ext fun v ↦ by
    simp [AlternatingMap.compLinearMap_apply]
  map_add' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| AlternatingMap.ext fun _ ↦ rfl

/-- Canonical `ℝ`-basis of `unitaryInvSubmodule N q` in the stable range $q < N$
(`\label{thm:br-ieb-main}`). -/
@[expose] def unitaryInvBasis {N q : ℕ} (hq : q < N) :
    Module.Basis (UnitaryWedgeIndex N q) ℝ (unitaryInvSubmodule N q) := by
  have hmem : ∀ S : UnitaryWedgeIndex N q, unitaryWedgeBasisVec N q S ∈ unitaryInvSubmodule N q :=
    fun S ↦ unitaryTraceSpan_le_inv N q (by
      rw [unitaryTraceSpan_eq_finset_span]; exact Submodule.subset_span ⟨S, rfl⟩)
  let vec : UnitaryWedgeIndex N q → unitaryInvSubmodule N q :=
    fun S ↦ ⟨unitaryWedgeBasisVec N q S, hmem S⟩
  have hli : LinearIndependent ℝ vec :=
    LinearIndependent.of_comp (unitaryInvSubmodule N q).subtype
      (linearIndependent_hermTraceWedge hq)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    intro ω _
    have h1 : ω.1 ∈ Submodule.span ℝ (Set.range (unitaryWedgeBasisVec N q)) := by
      rw [← unitaryTraceSpan_eq_finset_span, ← unitaryInvSubmodule_eq_unitaryTraceSpan hq]
      exact ω.2
    have hmap : (Submodule.span ℝ (Set.range vec)).map (unitaryInvSubmodule N q).subtype =
        Submodule.span ℝ (Set.range (unitaryWedgeBasisVec N q)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Submodule.mem_map] at h1
    obtain ⟨η, hη, hEq⟩ := h1
    rwa [show ω = η from Subtype.ext hEq.symm]
  exact Module.Basis.mk hli hspan

/-- Canonical `ℝ`-basis of `weylUnitaryInvRealSubmodule N q` in the stable range $q < N$
(`\label{thm:br-ieb-main}`). -/
@[expose] def orthogInvBasis {N q : ℕ} (hq : q < N) :
    Module.Basis (OrthogWedgeIndex N q) ℝ (weylUnitaryInvRealSubmodule N q) := by
  have hmem : ∀ S : OrthogWedgeIndex N q,
      orthogWedgeBasisVec N q S ∈ weylUnitaryInvRealSubmodule N q :=
    fun S ↦ orthogTraceSpan_le_inv N q (by
      rw [orthogTraceSpan_eq_finset_span]; exact Submodule.subset_span ⟨S, rfl⟩)
  let vec : OrthogWedgeIndex N q → weylUnitaryInvRealSubmodule N q :=
    fun S ↦ ⟨orthogWedgeBasisVec N q S, hmem S⟩
  have hli : LinearIndependent ℝ vec :=
    LinearIndependent.of_comp (weylUnitaryInvRealSubmodule N q).subtype
      (linearIndependent_realTraceWedge hq)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    intro ω _
    have h1 : ω.1 ∈ Submodule.span ℝ (Set.range (orthogWedgeBasisVec N q)) := by
      rw [← orthogTraceSpan_eq_finset_span, ← weylUnitaryInvRealSubmodule_eq_orthogTraceSpan hq]
      exact ω.2
    have hmap : (Submodule.span ℝ (Set.range vec)).map
        (weylUnitaryInvRealSubmodule N q).subtype =
        Submodule.span ℝ (Set.range (orthogWedgeBasisVec N q)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Submodule.mem_map] at h1
    obtain ⟨η, hη, hEq⟩ := h1
    rwa [show ω = η from Subtype.ext hEq.symm]
  exact Module.Basis.mk hli hspan

/-- **Cartan–Koszul–Chevalley Theorem on $\mathfrak{p}_{\mathbb{C}}(N)$ ($q < N$)**:
`unitaryInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (unitaryWeightSpace N) q`
($\Lambda^q(x_3, x_5, \dots, x_{2N-1})$) (`\label{thm:br-ieb-main}`). -/
@[expose] def unitaryInvEquivExterior {N q : ℕ} (hq : q < N) :
    unitaryInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (unitaryWeightSpace N) q :=
  (unitaryInvBasis hq).equiv
    (oddGenHomogeneousSubmoduleBasis ℝ (unitaryWeightSpace N) (unitaryWeightBasis N) q)
    (unitaryWedgeIndexEquiv N q)

/-- **Cartan–Koszul–Chevalley Theorem on $\mathfrak{su}(N)$ ($q < N$)**:
`suInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (unitaryWeightSpace N) q`
($\mathrm{Hom}_{\mathrm{SU}(N)}(\Lambda^q \mathfrak{su}(N), \mathbb{R}) \cong
\Lambda^q(x_3, x_5, \dots, x_{2N-1})$) (`\label{thm:br-ieb-main}`). -/
@[expose] def suInvEquivExterior {N q : ℕ} (hq : q < N) :
    suInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (unitaryWeightSpace N) q :=
  (unitaryInvEquivSuInv N q).symm.trans (unitaryInvEquivExterior hq)

/-- **Stable Complex Exterior Isomorphism ($q < N$)**:
`unitaryInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableComplexWeightSpace q`
(`\label{thm:br-ieb-main}`). -/
@[expose] def unitaryInvEquivStableExterior {N q : ℕ} (hq : q < N) :
    unitaryInvSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableComplexWeightSpace q :=
  (unitaryInvBasis hq).equiv
    (oddGenHomogeneousSubmoduleBasis ℝ stableComplexWeightSpace stableComplexWeightBasis q)
    (unitaryWedgeIndexEquivStable hq)

/-- **Cartan–Borel Theorem on $\mathrm{Sym}^0_N(\mathbb{R})$ ($q < N$)**:
`weylUnitaryInvRealSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (orthogWeightSpace N) q`
($\Lambda^q(x_5, x_9, \dots, x_{4\lfloor(N-1)/4\rfloor + 1})$) (`\label{thm:br-ieb-main}`). -/
@[expose] def orthogInvEquivExterior {N q : ℕ} (hq : q < N) :
    weylUnitaryInvRealSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ (orthogWeightSpace N) q :=
  (orthogInvBasis hq).equiv
    (oddGenHomogeneousSubmoduleBasis ℝ (orthogWeightSpace N) (orthogWeightBasis N) q)
    (orthogWedgeIndexEquiv N q)

/-- **Stable Real Exterior Isomorphism ($q < N$)**:
`weylUnitaryInvRealSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableRealWeightSpace q`
(`\label{thm:br-ieb-main}`). -/
@[expose] def orthogInvEquivStableExterior {N q : ℕ} (hq : q < N) :
    weylUnitaryInvRealSubmodule N q ≃ₗ[ℝ] oddGenHomogeneousSubmodule ℝ stableRealWeightSpace q :=
  (orthogInvBasis hq).equiv
    (oddGenHomogeneousSubmoduleBasis ℝ stableRealWeightSpace stableRealWeightBasis q)
    (orthogWedgeIndexEquivStable hq)

/-- Concrete degree-`3` witness on `su(4)`: `dim Hom_{SU(4)}(Λ³ su(4), ℝ) = 1`
(`\label{prop:br-ieb-witness}`). -/
theorem finrank_suInv_four_three : Module.finrank ℝ (suInvSubmodule 4 3) = 1 := by
  have e := (unitaryInvEquivSuInv 4 3).symm
  rw [e.finrank_eq]
  let b := unitaryInvBasis (N := 4) (q := 3) (by decide)
  have huniq : Unique (UnitaryWedgeIndex 4 3) :=
    { default := ⟨{2}, by simp, by simp⟩
      uniq := fun ⟨S, hS, hsum⟩ ↦ Subtype.ext <| by
        ext j; simp only [Finset.mem_singleton]; constructor
        · intro hj
          have h1 := Finset.single_le_sum (f := fun k ↦ 2 * k - 1) (fun _ _ ↦ Nat.zero_le _) hj
          have h2 := (hS j hj).1; omega
        · rintro rfl
          by_contra hnot
          have hall : ∀ k ∈ S, 5 ≤ 2 * k - 1 := fun k hk ↦ by
            have h2 := (hS k hk).1
            have hne : k ≠ 2 := fun h ↦ hnot (h ▸ hk)
            omega
          rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
          · simp at hsum
          · have h1 := Finset.single_le_sum (f := fun x ↦ 2 * x - 1) (fun _ _ ↦ Nat.zero_le _) hk
            have := hall k hk; omega }
  let eR : unitaryInvSubmodule 4 3 ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ b.repr v huniq.default
      invFun := fun c ↦ c • b huniq.default
      left_inv := fun v ↦ by
        have hv := b.linearCombination_repr v
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hv
        conv_rhs => rw [← hv]
        by_cases h0 : b.repr v huniq.default = 0
        · have hempty : (b.repr v).support = ∅ := by
            ext x; simp [huniq.uniq x, h0]
          rw [hempty, Finset.sum_empty]; simp [h0]
        · have hsing : (b.repr v).support = {huniq.default} := by
            ext x; simp [huniq.uniq x, h0]
          rw [hsing, Finset.sum_singleton]
      right_inv := fun c ↦ by simp
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
  exact eR.finrank_eq.trans (Module.finrank_self ℝ)

/-- Concrete degree-`5` witness on `Sym⁰_6(ℝ)`: `dim Hom_{SO(6)}(Λ⁵ Sym⁰_6(ℝ), ℝ) = 1`
(`\label{prop:br-ieb-witness}`). -/
theorem finrank_orthogInv_six_five :
    Module.finrank ℝ (weylUnitaryInvRealSubmodule 6 5) = 1 := by
  let b := orthogInvBasis (N := 6) (q := 5) (by decide)
  have huniq : Unique (OrthogWedgeIndex 6 5) :=
    { default := ⟨{1}, by simp, by simp⟩
      uniq := fun ⟨S, hS, hsum⟩ ↦ Subtype.ext <| by
        ext m; simp only [Finset.mem_singleton]; constructor
        · intro hm
          have h1 := Finset.single_le_sum (f := fun k ↦ 4 * k + 1) (fun _ _ ↦ Nat.zero_le _) hm
          have h2 := (hS m hm).1; omega
        · rintro rfl
          by_contra hnot
          rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
          · simp at hsum
          · have h1 := Finset.single_le_sum (f := fun x ↦ 4 * x + 1) (fun _ _ ↦ Nat.zero_le _) hk
            have h2 := (hS k hk).1
            have hne : k ≠ 1 := fun h ↦ hnot (h ▸ hk)
            omega }
  let eR : weylUnitaryInvRealSubmodule 6 5 ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ b.repr v huniq.default
      invFun := fun c ↦ c • b huniq.default
      left_inv := fun v ↦ by
        have hv := b.linearCombination_repr v
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hv
        conv_rhs => rw [← hv]
        by_cases h0 : b.repr v huniq.default = 0
        · have hempty : (b.repr v).support = ∅ := by
            ext x; simp [huniq.uniq x, h0]
          rw [hempty, Finset.sum_empty]; simp [h0]
        · have hsing : (b.repr v).support = {huniq.default} := by
            ext x; simp [huniq.uniq x, h0]
          rw [hsing, Finset.sum_singleton]
      right_inv := fun c ↦ by simp
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp }
  exact eR.finrank_eq.trans (Module.finrank_self ℝ)

end PaperLib.Algebra.KTheory.BorelRegulator.InvariantExteriorBasis
