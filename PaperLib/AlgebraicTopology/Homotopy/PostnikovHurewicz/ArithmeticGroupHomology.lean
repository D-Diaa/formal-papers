/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
public import PaperLib.Algebra.KTheory.NeatCongruence.HomologyFiniteGeneration
public import PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG

import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# All-Degree Finite Generation of Arithmetic Group Homology for `GL_N(𝓞 F₀)` and `SL_N(𝓞 F₀)`

Extends the equivariant Bar–Voronoï resolution of `GL_N(𝓞 F₀)` from
`PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology` to prove all-degree homological finite
generation for both `GL_N(𝓞 F₀)` and `SL_N(𝓞 F₀)` over every number field `F₀` and rank `1 ≤ N`:

1. **All-Degree Strict-Chain Orbit Finiteness**: injects the `congThreeKer F₀ N`-orbits of strict
   chains of any length `r : ℕ` in `VoronoiFace F₀ N` into subsets of the finite minimal-vector set
   of the top-face orbit representative, removing all degree caps.
2. **All-Degree `GL_N(𝓞 F₀)` Homology Finiteness (`isHomologyFinGen_gl`,
   `addGroupFG_arithHomology_all`)**: constructs a projective resolution of `ℤ` over
   `ℤ[GL_N(𝓞 F₀)]` by finitely generated free modules in every degree `n : ℕ`.
3. **Finite-Index Restriction and `SL_N(𝓞 F₀)` Retract (`isHomologyFinGen_augSL`,
   `addGroupFG_groupHomology_sl`)**: restricts the free resolution to the finite-index normal
   subgroup `AugSL F₀ N ↪ GL_N(𝓞 F₀)` (`2 ≤ N`) and retracts onto `SL_N(𝓞 F₀)` via the split
   projection `AugSL F₀ N ↠ SL_N(𝓞 F₀)`, covering `N = 1` by finiteness of `SL_1(𝓞 F₀)`.
-/

public noncomputable section

open CategoryTheory Finset Function Limits Matrix Module NumberField Set
open PaperLib.AlgebraicKTheory.SimplicialPoset
open PaperLib.Algebra.KTheory.HomologyFinGen
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.BassMilnorSerre.ScalarUnitAugment
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open scoped BigOperators Matrix MonoidAlgebra NumberField
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArithmeticGroupHomology

/-! ### 0. Transparent Simplicial Face Model and Poset Complex Identification -/

private def sFace {P : Type} [Preorder P] {p : ℕ} (i : Fin (p + 2))
    (σ : StrictChain P (p + 1)) : StrictChain P p :=
  ⟨σ ∘ i.succAbove, σ.strictMono'.comp (Fin.strictMono_succAbove i)⟩

private def sBoundary (P : Type) [Preorder P] (p : ℕ) :
    PosetChain P (p + 1) →ₗ[ℤ] PosetChain P p :=
  Finsupp.linearCombination ℤ fun σ ↦
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (sFace i σ) (1 : ℤ)

private theorem sBoundary_single {P : Type} [Preorder P] (p : ℕ) (σ : StrictChain P (p + 1)) :
    sBoundary P p (Finsupp.single σ (1 : ℤ)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (sFace i σ) (1 : ℤ) := by
  simp [sBoundary]

private theorem sBoundary_comp_sBoundary (P : Type) [PartialOrder P] (p : ℕ) :
    (sBoundary P p).comp (sBoundary P (p + 1)) = 0 :=
  voronoiBoundary_comp_voronoiBoundary p

private def sPosetCpx (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℤ (PosetChain (VoronoiFace F N) n))
    (fun n ↦ ModuleCat.ofHom (sBoundary (VoronoiFace F N) n)) fun n ↦
      ModuleCat.hom_ext (sBoundary_comp_sBoundary _ n)

private theorem sPosetCpx_d (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (z : PosetChain (VoronoiFace F N) (n + 1)) :
    ((sPosetCpx F N).d (n + 1) n).hom z = sBoundary (VoronoiFace F N) n z := by
  dsimp only [sPosetCpx]
  exact congrArg (fun f : ModuleCat.of ℤ _ ⟶ ModuleCat.of ℤ _ ↦ f.hom z) (ChainComplex.of_d _ _ n)

private def sPosetIso (F : Type) [Field F] [NumberField F] (N : ℕ) :
    sPosetCpx F N ≅ posetCpx F N :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact (posetCpx_d F N j z).trans (sPosetCpx_d F N j z).symm

/-! ### 1. All-Degree Strict-Chain Orbit Finiteness in `VoronoiFace F₀ N` -/

/-- For every number field `F₀`, `1 ≤ N`, and arbitrary chain length `r : ℕ`, the level-`3`
congruence subgroup `congThreeKer F₀ N` has finitely many orbits on strict `r`-chains of Voronoï
faces. -/
private theorem finite_orbit_strictChain_all (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (r : ℕ) :
    Finite (MulAction.orbitRel.Quotient (congThreeKer F₀ N)
      (StrictChain (VoronoiFace F₀ N) r)) := by
  classical
  let Γ := congThreeKer F₀ N
  let OrbZero := MulAction.orbitRel.Quotient Γ (VoronoiFace F₀ N)
  have hfin0 : Finite (MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) 0)) :=
    (face_orbit_bound F₀ hN (Nat.zero_le _)).1
  let toOrb0 : MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) 0) → OrbZero :=
    Quotient.map' (fun σ ↦ σ 0) fun _ _ ⟨γ, hγ⟩ ↦
      ⟨γ, congrArg (fun τ : StrictChain (VoronoiFace F₀ N) 0 ↦ τ 0) hγ⟩
  have hsurj0 : Function.Surjective toOrb0 := fun z ↦
    Quotient.inductionOn' z fun S ↦
      ⟨Quotient.mk'' ⟨fun _ ↦ S, fun i j h ↦
        absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h.ne⟩, rfl⟩
  have : Finite OrbZero := Finite.of_surjective toOrb0 hsurj0
  let OrbR := MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) r)
  let topOrb (o : OrbR) : OrbZero := Quotient.mk'' (o.out (Fin.last r))
  have htop_ex (o : OrbR) : ∃ γ : Γ, γ • (o.out (Fin.last r)) = (topOrb o).out :=
    Quotient.exact (Quotient.out_eq (topOrb o))
  let repChain (o : OrbR) : StrictChain (VoronoiFace F₀ N) r := (htop_ex o).choose • o.out
  have hrep_top (o : OrbR) : repChain o (Fin.last r) = (topOrb o).out :=
    (htop_ex o).choose_spec
  have hrep_mk (o : OrbR) : (Quotient.mk'' (repChain o) : OrbR) = o :=
    (Quotient.sound' (show MulAction.orbitRel Γ _ (repChain o) o.out from
      ⟨(htop_ex o).choose, rfl⟩)).trans (Quotient.out_eq o)
  have hcast : ∀ {c₁ c₂ : OrbZero}
      {f₁ : Fin r → Set ↥c₁.out.vecs} {f₂ : Fin r → Set ↥c₂.out.vecs},
      (⟨c₁, f₁⟩ : Σ c : OrbZero, Fin r → Set ↥c.out.vecs) = ⟨c₂, f₂⟩ →
      ∀ i v (h1 : v ∈ c₁.out.vecs) (h2 : v ∈ c₂.out.vecs),
        (⟨v, h1⟩ ∈ f₁ i ↔ ⟨v, h2⟩ ∈ f₂ i) := by
    rintro c₁ _ f₁ f₂ h i v h1 h2
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq hf
    rfl
  let encode : OrbR → Σ c : OrbZero, Fin r → Set ↥c.out.vecs := fun o ↦
    ⟨topOrb o, fun i ↦ {v : ↥(topOrb o).out.vecs | v.1 ∈ (repChain o i.castSucc).vecs}⟩
  have hinj : Function.Injective encode := by
    intro o₁ o₂ h
    have hc : topOrb o₁ = topOrb o₂ := congrArg Sigma.fst h
    have hrep_eq : repChain o₁ = repChain o₂ := by
      refine StrictChain.ext (funext fun j ↦ ?_)
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [hrep_top o₁, hrep_top o₂, hc]
      · refine VoronoiFace.ext (Finset.ext fun v ↦ ?_)
        have hsub₁ : (repChain o₁ i.castSucc).vecs ⊆ (topOrb o₁).out.vecs := by
          rw [← hrep_top o₁]
          exact (repChain o₁).strictMono'.monotone (Fin.le_last i.castSucc)
        have hsub₂ : (repChain o₂ i.castSucc).vecs ⊆ (topOrb o₂).out.vecs := by
          rw [← hrep_top o₂]
          exact (repChain o₂).strictMono'.monotone (Fin.le_last i.castSucc)
        constructor
        · intro hv
          have hv1 : v ∈ (topOrb o₁).out.vecs := hsub₁ hv
          have hv2 : v ∈ (topOrb o₂).out.vecs := hc ▸ hv1
          exact (hcast h i v hv1 hv2).mp hv
        · intro hv
          have hv2 : v ∈ (topOrb o₂).out.vecs := hsub₂ hv
          have hv1 : v ∈ (topOrb o₁).out.vecs := hc.symm ▸ hv2
          exact (hcast h i v hv1 hv2).mpr hv
    rw [← hrep_mk o₁, ← hrep_mk o₂, hrep_eq]
  exact Finite.of_injective encode hinj

/-! ### 2. Equivariant Bar–Voronoï Resolution with Finite Free Basis in Every Degree -/

private structure BarCell (F : Type) [Field F] [NumberField F] (N n : ℕ) where
  p : ℕ
  r : ℕ
  degEq : r + p = n
  bar : Fin (p + 1) → GL (Fin N) (𝓞 F) ⧸ congThreeKer F N
  chain : StrictChain (VoronoiFace F N) r

private scoped instance instCellAction (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (BarCell F N n) where
  smul g w := ⟨w.p, w.r, w.degEq, g • w.bar, g • w.chain⟩
  one_smul w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (one_smul _ _) (one_smul _ _)
  mul_smul g₁ g₂ w := by
    cases w
    exact congrArg₂ (BarCell.mk _ _ _) (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _)

private theorem quot_smul_eq (F₀ : Type) [Field F₀] (N : ℕ)
    [Normal : (congThreeKer F₀ N).Normal] (g : GL (Fin N) (𝓞 F₀))
    (x : GL (Fin N) (𝓞 F₀) ⧸ congThreeKer F₀ N) :
    g • x = QuotientGroup.mk' (congThreeKer F₀ N) g * x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (congThreeKer F₀ N) x
  exact (map_mul (QuotientGroup.mk' (congThreeKer F₀ N)) g h).symm

private theorem free_bar_cell (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) :
    IsCancelSMul (GL (Fin N) (𝓞 F₀)) (BarCell F₀ N n) := by
  have : (congThreeKer F₀ N).Normal :=
    MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  refine ⟨fun g₁ g₂ ⟨p, r, h, u, σ⟩ hgx ↦ ?_⟩
  have hbar : (g₂⁻¹ * g₁) • u = u := by
    rw [mul_smul, inv_smul_eq_iff]
    exact eq_of_heq (BarCell.mk.inj hgx).2.2.1
  have hch : (g₂⁻¹ * g₁) • σ = σ := by
    rw [mul_smul, inv_smul_eq_iff]
    exact eq_of_heq (BarCell.mk.inj hgx).2.2.2
  have hq0 : (g₂⁻¹ * g₁) • u 0 = u 0 := congrFun hbar 0
  rw [quot_smul_eq F₀ N] at hq0
  have hmem : g₂⁻¹ * g₁ ∈ congThreeKer F₀ N :=
    (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (hq0.trans (one_mul _).symm))
  have hstab : (⟨g₂⁻¹ * g₁, hmem⟩ : congThreeKer F₀ N) ∈
      MulAction.stabilizer (congThreeKer F₀ N) (σ 0) :=
    congrArg (fun τ : StrictChain _ _ ↦ τ 0) hch
  have hone : (⟨g₂⁻¹ * g₁, hmem⟩ : congThreeKer F₀ N) = 1 :=
    Subgroup.mem_bot.mp
      (free_cong_face F₀ hN (σ 0) ▸ MulAction.mem_stabilizer_iff.mp hstab)
  exact (inv_mul_eq_one.mp (congrArg Subtype.val hone)).symm

private theorem finite_orbit_barCell_all (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) :
    Finite (MulAction.orbitRel.Quotient (GL (Fin N) (𝓞 F₀)) (BarCell F₀ N n)) := by
  classical
  let G := GL (Fin N) (𝓞 F₀)
  let Γ := congThreeKer F₀ N
  have : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  let Q := G ⧸ Γ
  have : Finite (GL (Fin N) (𝓞 F₀ ⧸ natScaleIdeal F₀ 3)) :=
    (natCard_gl_quotient_natScaleIdeal_le F₀ N (by norm_num : 1 ≤ 3)).1
  let kerLift : Q →* GL (Fin N) (𝓞 F₀ ⧸ natScaleIdeal F₀ 3) :=
    QuotientGroup.kerLift (congruenceMap F₀ N (natScaleIdeal F₀ 3))
  have : Finite Q := Finite.of_injective kerLift (QuotientGroup.kerLift_injective _)
  let BarIdx := {x : ℕ × ℕ // x.2 + x.1 = n}
  let eqvIdx : Fin (n + 1) ≃ BarIdx :=
    { toFun := fun a ↦ ⟨(a.val, n - a.val), by omega⟩
      invFun := fun ⟨⟨p, _⟩, hi⟩ ↦ ⟨p, by
        dsimp only at hi
        omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext (Prod.ext rfl (by
        dsimp only at hi ⊢
        omega)) }
  have : Finite BarIdx := Finite.of_equiv (Fin (n + 1)) eqvIdx
  have (i : BarIdx) : Finite (MulAction.orbitRel.Quotient Γ
      (StrictChain (VoronoiFace F₀ N) i.1.2)) :=
    finite_orbit_strictChain_all F₀ hN i.1.2
  let CovN := Σ i : BarIdx, (Fin (i.1.1 + 1) → Q) ×
    MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) i.1.2)
  let toOrb : CovN → MulAction.orbitRel.Quotient G (BarCell F₀ N n) :=
    fun ⟨i, tup, o⟩ ↦ Quotient.mk'' ⟨i.1.1, i.1.2, i.2, tup, o.out⟩
  have hsurj : Function.Surjective toOrb := fun z ↦
    Quotient.inductionOn' z fun ⟨p, r, h, tup, σ⟩ ↦ by
      obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk'' σ :
        MulAction.orbitRel.Quotient Γ (StrictChain (VoronoiFace F₀ N) r)))
      refine ⟨⟨⟨(p, r), h⟩, tup, Quotient.mk'' σ⟩, Quotient.sound ⟨γ.1, ?_⟩⟩
      refine congrArg₂ (BarCell.mk p r h) (funext fun k ↦ ?_) hγ
      change γ.1 • tup k = tup k
      rw [quot_smul_eq F₀ N, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr γ.2,
        one_mul]
  exact Finite.of_surjective toOrb hsurj

private def barHorizFun (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    BarCell F N (n + 1) → MonoidAlgebra ℤ (BarCell F N n) :=
  fun w ↦ match w with
    | .mk 0 _ _ _ _ => 0
    | .mk (p' + 1) r h u σ =>
        ∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) •
          MonoidAlgebra.single ⟨p', r, Nat.succ.inj h, u ∘ i.succAbove, σ⟩ (1 : ℤ)

private def barVertFun (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    BarCell F N (n + 1) → MonoidAlgebra ℤ (BarCell F N n) :=
  fun w ↦ match w with
    | .mk _ 0 _ _ _ => 0
    | .mk p (r' + 1) h u σ =>
        (-1 : ℤ) ^ p • ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) •
          MonoidAlgebra.single ⟨p, r', Nat.succ_add r' p ▸ h |> Nat.succ.inj, u, sFace j σ⟩ (1 : ℤ)

private theorem constr_single {α M : Type} [AddCommMonoid M] [Module ℤ M] [SMulCommClass ℤ ℤ M]
    (f : α → M) (w : α) (c : ℤ) :
    (MonoidAlgebra.basis α ℤ).constr ℤ f (MonoidAlgebra.single w c) = c • f w := by
  rw [show MonoidAlgebra.single w c = c • (MonoidAlgebra.basis α ℤ) w by simp,
    map_smul, Module.Basis.constr_basis]

private def barHorizLin (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MonoidAlgebra ℤ (BarCell F N (n + 1)) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F N n) :=
  (MonoidAlgebra.basis (BarCell F N (n + 1)) ℤ).constr ℤ (barHorizFun F N n)

private theorem barHoriz_single (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (w : BarCell F N (n + 1)) (c : ℤ) :
    barHorizLin F N n (MonoidAlgebra.single w c) = c • barHorizFun F N n w :=
  constr_single (barHorizFun F N n) w c

private def barVertLin (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    MonoidAlgebra ℤ (BarCell F N (n + 1)) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F N n) :=
  (MonoidAlgebra.basis (BarCell F N (n + 1)) ℤ).constr ℤ (barVertFun F N n)

private theorem barVert_single (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (w : BarCell F N (n + 1)) (c : ℤ) :
    barVertLin F N n (MonoidAlgebra.single w c) = c • barVertFun F N n w :=
  constr_single (barVertFun F N n) w c

private def barDiffMap (F : Type) [Field F] [NumberField F] (N n : ℕ) :
    Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N (n + 1)) ⟶
      Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N n) :=
  Rep.ofHom
    { toLinearMap := barHorizLin F N n + barVertLin F N n
      isIntertwining' := fun g ↦ MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, barHoriz_single, barVert_single, one_smul,
          map_add]
        congr 1
        · rcases w with ⟨_ | p', r, h, u, σ⟩
          · exact (map_zero _).symm
          · change barHorizFun F N n ⟨p' + 1, r, h, g • u, g • σ⟩ = _
            simp only [barHorizFun, map_sum, map_zsmul, Representation.ofMulAction_single]
            rfl
        · rcases w with ⟨p, _ | r', h, u, σ⟩
          · exact (map_zero _).symm
          · change barVertFun F N n ⟨p, r' + 1, h, g • u, g • σ⟩ = _
            simp only [barVertFun, map_zsmul, map_sum, Representation.ofMulAction_single]
            rfl }

private def barFaceRep (F : Type) [Field F] [NumberField F] (N : ℕ) :
    ChainComplex (Rep ℤ (GL (Fin N) (𝓞 F))) ℕ :=
  ChainComplex.of (fun n ↦ Rep.ofMulAction ℤ (GL (Fin N) (𝓞 F)) (BarCell F N n))
    (barDiffMap F N) fun n ↦ by
      have hhh : (barHorizLin F N n).comp (barHorizLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, MonoidAlgebra.lsingle_apply,
            barHoriz_single, one_smul]
          rcases w with ⟨_ | _ | p'', r, h, u, σ⟩
          · exact map_zero _
          · simp [barHorizFun, barHoriz_single]
          · have h2 : r + p'' = n := by omega
            simp only [barHorizFun, map_sum, map_zsmul, barHoriz_single, Finset.smul_sum,
              smul_smul, one_mul, ← pow_add]
            exact alt_double_sum
              (fun i j ↦ MonoidAlgebra.single
                (⟨p'', r, h2, (u ∘ i.succAbove) ∘ j.succAbove, σ⟩ : BarCell F N n) (1 : ℤ))
              fun q ↦ congrArg (MonoidAlgebra.single · (1 : ℤ))
                (congrArg₂ (BarCell.mk p'' r h2) (funext fun k ↦ congrArg u
                  (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)) rfl)
      have hvv : (barVertLin F N n).comp (barVertLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, MonoidAlgebra.lsingle_apply,
            barVert_single, one_smul]
          rcases w with ⟨p, _ | _ | r'', h, u, σ⟩
          · exact map_zero _
          · simp [barVertFun, barVert_single]
          · have h2 : r'' + p = n := by omega
            simp only [barVertFun, map_zsmul, map_sum, barVert_single, one_smul]
            have hpull : (-1 : ℤ) ^ p • ∑ i : Fin (r'' + 3), (-1 : ℤ) ^ (i : ℕ) •
                ((-1 : ℤ) ^ p • ∑ j : Fin (r'' + 2), (-1 : ℤ) ^ (j : ℕ) • MonoidAlgebra.single
                  (⟨p, r'', h2, u, sFace j (sFace i σ)⟩ : BarCell F N n) (1 : ℤ)) =
                ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • ∑ i : Fin (r'' + 3), ∑ j : Fin (r'' + 2),
                  (-1 : ℤ) ^ (i.val + j.val) • MonoidAlgebra.single
                    ⟨p, r'', h2, u, sFace j (sFace i σ)⟩ (1 : ℤ) := by
              simp only [Finset.smul_sum, smul_smul]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                congr 1
                rw [← pow_add]
                ring
            rw [hpull]
            exact (congrArg (((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • ·) (alt_double_sum _ fun q ↦
              congrArg (MonoidAlgebra.single · (1 : ℤ)) (congrArg₂ (BarCell.mk p r'' h2) rfl
                (StrictChain.ext (funext fun k ↦ congrArg σ
                  (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k)))))).trans (smul_zero _)
      have hhv : (barVertLin F N n).comp (barHorizLin F N (n + 1)) +
          (barHorizLin F N n).comp (barVertLin F N (n + 1)) = 0 :=
        MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
            MonoidAlgebra.lsingle_apply, barHoriz_single, barVert_single, one_smul]
          rcases w with ⟨_ | p', _ | r', h, u, σ⟩
          · simp [barHorizFun, barVertFun]
          · simp [barHorizFun, barVertFun, barHoriz_single]
          · simp [barHorizFun, barVertFun, barVert_single]
          · have h2 : r' + p' = n := by omega
            simp only [barHorizFun, barVertFun, map_sum, map_zsmul, barHoriz_single,
              barVert_single, one_smul]
            have hpull : (∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ p' •
                ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) • MonoidAlgebra.single
                  (⟨p', r', h2, u ∘ i.succAbove, sFace j σ⟩ : BarCell F N n) (1 : ℤ))) =
                (-1 : ℤ) ^ p' • ∑ j : Fin (r' + 2), (-1 : ℤ) ^ (j : ℕ) •
                  ∑ i : Fin (p' + 2), (-1 : ℤ) ^ (i : ℕ) • MonoidAlgebra.single
                    ⟨p', r', h2, u ∘ i.succAbove, sFace j σ⟩ (1 : ℤ) := by
              simp only [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                congr 1
                ring
            rw [hpull, pow_succ (-1 : ℤ) p', mul_neg_one, neg_smul, add_neg_cancel]
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, barDiffMap,
        Rep.hom_ofHom, Rep.zero_hom, LinearMap.add_comp, LinearMap.comp_add, hhh, hvv, zero_add,
        add_zero]
      exact hhv

private theorem barRep_d (F : Type) [Field F] [NumberField F] (N n : ℕ)
    (x : MonoidAlgebra ℤ (BarCell F N (n + 1))) :
    ((barFaceRep F N).d (n + 1) n).hom x = barHorizLin F N n x + barVertLin F N n x := by
  have hd : (barFaceRep F N).d (n + 1) n = barDiffMap F N n := by
    dsimp only [barFaceRep, ChainComplex.of]
    exact ChainComplex.of_d _ _ n
  exact congrArg (fun f ↦ f.hom x) hd

private def barFaceRes (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    ProjectiveResolution (Rep.trivial ℤ (GL (Fin N) (𝓞 F₀)) ℤ) :=
  let G := GL (Fin N) (𝓞 F₀)
  let Γ := congThreeKer F₀ N
  let Q := G ⧸ Γ
  let A₀ : Rep ℤ G := Rep.trivial ℤ G ℤ
  let CRep := barFaceRep F₀ N
  let πBarLin : MonoidAlgebra ℤ (BarCell F₀ N 0) →ₗ[ℤ] ℤ :=
    (MonoidAlgebra.basis (BarCell F₀ N 0) ℤ).constr ℤ fun _ ↦ (1 : ℤ)
  let πBarHom : CRep.X 0 ⟶ A₀ := Rep.ofHom
    { toLinearMap := πBarLin
      isIntertwining' := fun _ ↦ MonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
          Representation.ofMulAction_single, πBarLin, constr_single]
        rfl }
  let πRep : CRep ⟶ (ChainComplex.single₀ (Rep ℤ G)).obj A₀ :=
    (ChainComplex.toSingle₀Equiv CRep A₀).symm ⟨πBarHom,
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z ↦ by
        have hlin : πBarLin.comp (barHorizLin F₀ N 0 + barVertLin F₀ N 0) = 0 :=
          MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
            simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply,
              MonoidAlgebra.lsingle_apply, barHoriz_single, barVert_single, one_smul]
            have hcases : (p = 0 ∧ r = 1) ∨ (p = 1 ∧ r = 0) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [barHorizFun, barVertFun, pow_zero, one_smul, zero_add]
              rw [Fin.sum_univ_two]
              simp [πBarLin, constr_single]
            · simp only [barHorizFun, barVertFun, add_zero]
              rw [Fin.sum_univ_two]
              simp [πBarLin, constr_single]
        exact (congrArg πBarLin (barRep_d F₀ N 0 z)).trans (LinearMap.congr_fun hlin z)))⟩
  { complex := CRep
    projective := fun n ↦
      let _ : IsCancelSMul G (BarCell F₀ N n) := free_bar_cell F₀ hN n
      TauCeti.projective_ofMulAction ℤ (BarCell F₀ N n)
    π := πRep
    quasiIso := by
      classical
      have : Γ.Normal := MonoidHom.normal_ker (congruenceMap F₀ N (natScaleIdeal F₀ 3))
      let FG := forget₂ (Rep ℤ G) (ModuleCat.{0} ℤ)
      rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology πRep FG]
      let CMod := (FG.mapHomologicalComplex (ComplexShape.down ℕ)).obj CRep
      have hcmod_d : ∀ (n : ℕ) (x : MonoidAlgebra ℤ (BarCell F₀ N (n + 1))),
          (CMod.d (n + 1) n).hom x = barHorizLin F₀ N n x + barVertLin F₀ N n x :=
        fun n x ↦ barRep_d F₀ N n x
      let πPosFun (n : ℕ) : BarCell F₀ N n → PosetChain (VoronoiFace F₀ N) n :=
        fun w ↦ match w with
          | .mk 0 _ rfl _ σ => Finsupp.single σ (1 : ℤ)
          | .mk (_ + 1) _ _ _ _ => 0
      let πPosLin (n : ℕ) :
          MonoidAlgebra ℤ (BarCell F₀ N n) →ₗ[ℤ] PosetChain (VoronoiFace F₀ N) n :=
        (MonoidAlgebra.basis (BarCell F₀ N n) ℤ).constr ℤ (πPosFun n)
      let πPos : CMod ⟶ sPosetCpx F₀ N :=
        { f := fun n ↦ (ModuleCat.ofHom (πPosLin n) : CMod.X n ⟶ (sPosetCpx F₀ N).X n)
          comm' := fun i j hij ↦ by
            obtain rfl : j + 1 = i := hij
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : (sBoundary (VoronoiFace F₀ N) j).comp (πPosLin (j + 1)) =
                (πPosLin j).comp (barHorizLin F₀ N j + barVertLin F₀ N j) :=
              MonoidAlgebra.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
                simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply,
                  barHoriz_single, barVert_single, one_smul, map_add]
                rcases w with ⟨_ | _ | p'', r, h, u, σ⟩
                · obtain rfl : r = j + 1 := h
                  simp only [barHorizFun, barVertFun, pow_zero, one_smul, map_zero, zero_add,
                    map_sum, map_zsmul, πPosLin, constr_single, πPosFun, sBoundary_single]
                · rcases r with _ | r'
                  · obtain rfl : 0 = j := Nat.succ.inj h
                    obtain rfl : h = rfl := Subsingleton.elim _ _
                    simp only [πPosLin, constr_single, πPosFun, map_zero, barHorizFun, barVertFun,
                      map_sum, map_zsmul, one_smul, add_zero]
                    rw [Fin.sum_univ_two]
                    simp
                  · obtain rfl : r' + 1 = j := Nat.succ.inj h
                    obtain rfl : h = rfl := Subsingleton.elim _ _
                    simp only [πPosLin, constr_single, πPosFun, map_zero, barHorizFun, barVertFun,
                      map_sum, map_zsmul, one_smul, smul_zero, Finset.sum_const_zero, add_zero]
                    rw [Fin.sum_univ_two]
                    simp
                · rcases r with _ | r'
                  · simp [barHorizFun, barVertFun, πPosLin, constr_single, πPosFun]
                  · simp [barHorizFun, barVertFun, πPosLin, constr_single, πPosFun]
            exact (sPosetCpx_d F₀ N j (πPosLin (j + 1) z)).trans
              ((LinearMap.congr_fun hlin z).trans (congrArg (πPosLin j) (hcmod_d j z).symm)) }
      let ιPosLin (n : ℕ) :
          PosetChain (VoronoiFace F₀ N) n →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F₀ N n) :=
        Finsupp.linearCombination ℤ fun σ ↦
          MonoidAlgebra.single (⟨0, n, rfl, fun _ ↦ 1, σ⟩ : BarCell F₀ N n) (1 : ℤ)
      let ιPos : sPosetCpx F₀ N ⟶ CMod :=
        { f := fun n ↦ (ModuleCat.ofHom (ιPosLin n) : (sPosetCpx F₀ N).X n ⟶ CMod.X n)
          comm' := fun i j hij ↦ by
            obtain rfl : j + 1 = i := hij
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : (barHorizLin F₀ N j + barVertLin F₀ N j).comp (ιPosLin (j + 1)) =
                (ιPosLin j).comp (sBoundary (VoronoiFace F₀ N) j) :=
              Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
                simp only [ιPosLin, LinearMap.comp_apply, LinearMap.add_apply,
                  Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
                  barHoriz_single, barVert_single, barHorizFun, barVertFun, pow_zero,
                  zero_add, sBoundary_single, map_sum, map_zsmul]
            exact (hcmod_d j (ιPosLin (j + 1) z)).trans
              ((LinearMap.congr_fun hlin z).trans
                (congrArg (ιPosLin j) (sPosetCpx_d F₀ N j z).symm)) }
      have hsec : ιPos ≫ πPos = 𝟙 (sPosetCpx F₀ N) := by
        ext n : 1
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
        have hlin : (πPosLin n).comp (ιPosLin n) = LinearMap.id :=
          Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <| by
            simp [ιPosLin, πPosLin, constr_single, LinearMap.comp_apply, πPosFun]
        exact LinearMap.congr_fun hlin z
      let coneFun (n : ℕ) : BarCell F₀ N n → MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) :=
        fun ⟨p, r, h, u, σ⟩ ↦
          MonoidAlgebra.single ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ (1 : ℤ)
      let sStepLin (n : ℕ) :
          MonoidAlgebra ℤ (BarCell F₀ N n) →ₗ[ℤ] MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) :=
        (MonoidAlgebra.basis (BarCell F₀ N n) ℤ).constr ℤ (coneFun n)
      let homMat : ∀ i j : ℕ, CMod.X i ⟶ CMod.X j := fun i j ↦
        if h : i + 1 = j then
          (ModuleCat.ofHom (sStepLin i) : CMod.X i ⟶ CMod.X (i + 1)) ≫ eqToHom (h ▸ rfl)
        else 0
      have hhom_adj : ∀ n : ℕ, homMat n (n + 1) =
          (ModuleCat.ofHom (sStepLin n) : CMod.X n ⟶ CMod.X (n + 1)) := fun _ ↦ by simp [homMat]
      have hcons1 : ∀ (u : Fin 1 → Q),
          Fin.cons (1 : Q) u ∘ (1 : Fin 2).succAbove = fun _ ↦ (1 : Q) := fun _ ↦
        funext fun k ↦ by
          fin_cases k
          rfl
      have hnull_eq : 𝟙 CMod - (πPos ≫ ιPos) = Homotopy.nullHomotopicMap homMat := by
        ext n : 1
        cases n with
        | zero =>
            rw [ChainComplex.nullHomotopicMap_f_zero, hhom_adj 0]
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : LinearMap.id - (ιPosLin 0).comp (πPosLin 0) =
                (barHorizLin F₀ N 0 + barVertLin F₀ N 0).comp (sStepLin 0) :=
              MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
                obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
                obtain rfl : h = rfl := Subsingleton.elim _ _
                simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                  LinearMap.add_apply, MonoidAlgebra.lsingle_apply, πPosLin, ιPosLin, sStepLin,
                  constr_single, one_smul, coneFun, πPosFun, Finsupp.linearCombination_single,
                  barHoriz_single, barVert_single, barHorizFun, barVertFun, add_zero]
                rw [Fin.sum_univ_two]
                simp [Fin.cons_comp_succ, hcons1, sub_eq_add_neg]
            exact (LinearMap.congr_fun hlin z).trans (hcmod_d 0 (sStepLin 0 z)).symm
        | succ n =>
            rw [ChainComplex.nullHomotopicMap_f_succ, hhom_adj n, hhom_adj (n + 1)]
            refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
            have hlin : LinearMap.id - (ιPosLin (n + 1)).comp (πPosLin (n + 1)) =
                (sStepLin n).comp (barHorizLin F₀ N n + barVertLin F₀ N n) +
                  (barHorizLin F₀ N (n + 1) + barVertLin F₀ N (n + 1)).comp (sStepLin (n + 1)) :=
              MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
                simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
                  LinearMap.add_apply, MonoidAlgebra.lsingle_apply, map_add, πPosLin, sStepLin,
                  constr_single, coneFun, barHoriz_single, barVert_single, one_smul]
                have hvert_cancel :
                    (sStepLin n) (barVertFun F₀ N n ⟨p, r, h, u, σ⟩) +
                      barVertFun F₀ N (n + 1)
                        ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ = 0 := by
                  rcases r with _ | r'
                  · simp [barVertFun]
                  · simp only [barVertFun, sStepLin, map_zsmul, map_sum, constr_single, one_smul,
                      coneFun]
                    rw [pow_succ (-1 : ℤ) p, mul_neg_one, neg_smul, add_neg_cancel]
                have hhoriz_id :
                    (sStepLin n) (barHorizFun F₀ N n ⟨p, r, h, u, σ⟩) +
                      barHorizFun F₀ N (n + 1)
                        ⟨p + 1, r, congrArg Nat.succ h, Fin.cons 1 u, σ⟩ =
                    MonoidAlgebra.single ⟨p, r, h, u, σ⟩ (1 : ℤ) -
                      (ιPosLin (n + 1)) (πPosFun (n + 1) ⟨p, r, h, u, σ⟩) := by
                  rcases p with _ | p'
                  · obtain rfl : r = n + 1 := h
                    simp only [barHorizFun, map_zero, zero_add, ιPosLin, πPosFun,
                      Finsupp.linearCombination_single, one_smul]
                    rw [Fin.sum_univ_two]
                    simp [Fin.cons_comp_succ, hcons1, sub_eq_add_neg]
                  · simp only [barHorizFun, πPosFun, sStepLin, map_zero, sub_zero, map_sum,
                      map_zsmul, constr_single, one_smul, coneFun]
                    rw [Fin.sum_univ_succ (n := p' + 2)]
                    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
                      Fin.cons_comp_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
                      Finset.sum_neg_distrib]
                    have hbar_ext : ∀ (h₁ h₂ : r + (p' + 1) = n + 1) {u₁ u₂ : Fin (p' + 2) → Q},
                        u₁ = u₂ → (⟨p' + 1, r, h₁, u₁, σ⟩ : BarCell F₀ N (n + 1)) =
                          ⟨p' + 1, r, h₂, u₂, σ⟩ := by
                      rintro _ _ _ _ rfl
                      rfl
                    have hhead : (⟨p' + 1, r, Nat.succ.inj (congrArg Nat.succ h), u, σ⟩ :
                        BarCell F₀ N (n + 1)) = ⟨p' + 1, r, h, u, σ⟩ := hbar_ext _ _ rfl
                    have htail : (∑ x : Fin (p' + 2), (-1 : ℤ) ^ (x : ℕ) • MonoidAlgebra.single
                        (⟨p' + 1, r, congrArg Nat.succ (Nat.succ.inj h),
                          Fin.cons 1 (u ∘ x.succAbove), σ⟩ : BarCell F₀ N (n + 1)) (1 : ℤ)) =
                        ∑ x : Fin (p' + 2), (-1 : ℤ) ^ (x : ℕ) • MonoidAlgebra.single
                          ⟨p' + 1, r, Nat.succ.inj (congrArg Nat.succ h),
                            Fin.cons 1 u ∘ x.succ.succAbove, σ⟩ (1 : ℤ) :=
                      Finset.sum_congr rfl fun x _ ↦ congrArg ((-1 : ℤ) ^ (x : ℕ) • ·)
                        (congrArg (MonoidAlgebra.single · (1 : ℤ))
                          (hbar_ext _ _ (funext fun k ↦ Fin.cases rfl
                            (fun _ ↦ by simp [Fin.succ_succAbove_succ]) k)))
                    rw [hhead, htail]
                    abel
                have hrearr : ∀ (a b c d : MonoidAlgebra ℤ (BarCell F₀ N (n + 1))),
                    (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
                rw [hrearr, hhoriz_id, hvert_cancel, add_zero]
            let z0 : MonoidAlgebra ℤ (BarCell F₀ N (n + 1)) := z
            have hz1 := LinearMap.congr_fun hlin z0
            change z0 - ιPosLin (n + 1) (πPosLin (n + 1) z0) =
              sStepLin n (barHorizLin F₀ N n z0 + barVertLin F₀ N n z0) +
                (barHorizLin F₀ N (n + 1) (sStepLin (n + 1) z0) +
                  barVertLin F₀ N (n + 1) (sStepLin (n + 1) z0)) at hz1
            exact hz1.trans (congrArg₂ (· + ·) (congrArg (sStepLin n) (hcmod_d n z0).symm)
              (hcmod_d (n + 1) (sStepLin (n + 1) z0)).symm)
      let heqv : HomotopyEquiv CMod (sPosetCpx F₀ N) :=
        { hom := πPos
          inv := ιPos
          homotopyHomInvId := (Homotopy.equivSubZero.symm ((Homotopy.ofEq hnull_eq).trans
            (Homotopy.nullHomotopy homMat fun i j hij ↦ by
              simp only [ComplexShape.down_Rel] at hij
              simp [homMat, hij]))).symm
          homotopyInvHomId := Homotopy.ofEq hsec }
      have : QuasiIso πPos := by
        rw [quasiIso_iff]
        intro m
        rw [quasiIsoAt_iff_isIso_homologyMap]
        exact ⟨(heqv.toHomologyIso m).inv, (heqv.toHomologyIso m).hom_inv_id,
          (heqv.toHomologyIso m).inv_hom_id⟩
      let isoTgt : (FG.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          ((ChainComplex.single₀ (Rep ℤ G)).obj A₀) ≅
            (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) :=
        (HomologicalComplex.singleMapHomologicalComplex FG (ComplexShape.down ℕ) 0).app A₀
      have : QuasiIso (posetAug F₀ N) := poset_quasi_iso F₀ hN
      have hcomm_π : (FG.mapHomologicalComplex (ComplexShape.down ℕ)).map πRep ≫ isoTgt.hom =
          πPos ≫ (sPosetIso F₀ N).hom ≫ posetAug F₀ N := by
        refine HomologicalComplex.to_single_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
        have hπ0 : πRep.f 0 = πBarHom := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        have hp0 : (posetAug F₀ N).f 0 = ModuleCat.ofHom augment :=
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
        have ht0 : isoTgt.hom.f 0 = 𝟙 (FG.obj A₀) :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self FG (ComplexShape.down ℕ) 0 A₀
        have hlhs : (((FG.mapHomologicalComplex (ComplexShape.down ℕ)).map πRep ≫
            isoTgt.hom).f 0).hom z = πBarLin z :=
          (congrArg (fun g ↦ g.hom ((FG.map (πRep.f 0)).hom z)) ht0).trans
            (congrArg (fun g ↦ (FG.map g).hom z) hπ0)
        have hs0 : ((sPosetIso F₀ N).hom.f 0).hom (πPosLin 0 z) = πPosLin 0 z :=
          rfl
        have hrhs : ((πPos ≫ (sPosetIso F₀ N).hom ≫ posetAug F₀ N).f 0).hom z =
            augment (πPosLin 0 z) :=
          (congrArg (fun g ↦ g.hom (((sPosetIso F₀ N).hom.f 0).hom (πPosLin 0 z))) hp0).trans
            (congrArg augment hs0)
        have hlin : πBarLin = augment.comp (πPosLin 0) :=
          MonoidAlgebra.lhom_ext' fun ⟨p, r, h, u, σ⟩ ↦ LinearMap.ext_ring <| by
            obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
            obtain rfl : h = rfl := Subsingleton.elim _ _
            simp [πBarLin, πPosLin, constr_single, LinearMap.comp_apply, πPosFun]
        exact hlhs.trans ((LinearMap.congr_fun hlin z).trans hrhs.symm)
      rw [← quasiIso_iff_comp_right _ isoTgt.hom, hcomm_π]
      infer_instance }

/-- Reindexing isomorphism `Rep.free ℤ G α ≅ Rep.free ℤ G β` from an equivalence `α ≃ β`. -/
private def freeIsoEquiv {G α β : Type} [Group G] (e : α ≃ β) :
    Rep.free ℤ G α ≅ Rep.free ℤ G β := by
  let bG : Module.Basis (Σ _ : α, G) ℤ (α →₀ ℤ[G]) :=
    Finsupp.basis fun _ : α ↦ MonoidAlgebra.basis G ℤ
  let eIdx : (Σ _ : β, G) ≃ (Σ _ : α, G) :=
    { toFun := fun ⟨b, g⟩ ↦ ⟨e.symm b, g⟩
      invFun := fun ⟨a, g⟩ ↦ ⟨e a, g⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hbAct : ∀ (g₁ g₂ : G) (b : β),
      (Rep.free ℤ G α).ρ g₁ (bG (eIdx ⟨b, g₂⟩)) = bG (eIdx ⟨b, g₁ * g₂⟩) := fun g₁ g₂ b ↦ by
    change Representation.free ℤ G α g₁ (bG ⟨e.symm b, g₂⟩) = bG ⟨e.symm b, g₁ * g₂⟩
    simp only [bG, Finsupp.coe_basis, MonoidAlgebra.basis_apply, Representation.free_single_single]
  exact (Rep.mkIso ((Rep.free ℤ G α).ρ.freeEquivOfBasis bG eIdx hbAct)).symm

private theorem barFaceRes_exists_fgFree (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) :
    ∃ r : ℕ,
      Nonempty ((barFaceRes F₀ hN).complex.X n ≅ Rep.free ℤ (GL (Fin N) (𝓞 F₀)) (Fin r)) := by
  classical
  let G := GL (Fin N) (𝓞 F₀)
  let _ : IsCancelSMul G (BarCell F₀ N n) := free_bar_cell F₀ hN n
  have : Finite (MulAction.orbitRel.Quotient G (BarCell F₀ N n)) :=
    finite_orbit_barCell_all F₀ hN n
  let _ : Fintype (MulAction.orbitRel.Quotient G (BarCell F₀ N n)) := Fintype.ofFinite _
  refine ⟨Fintype.card (MulAction.orbitRel.Quotient G (BarCell F₀ N n)),
    ⟨TauCeti.ofMulActionIsoFree ℤ (BarCell F₀ N n) ≪≫
      freeIsoEquiv (Fintype.equivFin (MulAction.orbitRel.Quotient G (BarCell F₀ N n)))⟩⟩

/-! ### 3. Generic Unbounded Free-Resolution Descent and Finite-Index Restriction -/

private theorem isHomologyFinGen_of_fgFreeRes {G : Type} [Group G]
    (res : ProjectiveResolution (Rep.trivial ℤ G ℤ))
    (hfree : ∀ n : ℕ, ∃ r : ℕ, Nonempty (res.complex.X n ≅ Rep.free ℤ G (Fin r))) :
    IsHomologyFinGen G :=
  (isHomologyFinGen_iff G).mpr fun k ↦ (isHomologyFinGenAt_iff G k).mpr fun M hM ↦ by
  obtain ⟨r, ⟨iso⟩⟩ := hfree k
  have hX : Module.Finite ℤ ((res.complex.coinvariantsTensorObj M).X k) := by
    let e1 := (((Rep.coinvariantsTensor ℤ G).obj M).mapIso iso).toLinearEquiv
    let e2 := Rep.coinvariantsTensorFreeLEquiv M (Fin r)
    let eAdd : (Fin r →₀ M.V) ≃+ ((res.complex.coinvariantsTensorObj M).X k) :=
      { toFun := fun y ↦ e1.symm (e2.symm y)
        invFun := fun x ↦ e2 (e1 x)
        left_inv := fun y ↦ by simp
        right_inv := fun x ↦ by simp
        map_add' := fun x y ↦ (congrArg e1.symm (e2.symm.map_add' x y)).trans
          (e1.symm.map_add' (e2.symm x) (e2.symm y)) }
    exact module_finite_int_of_addEquiv (module_finite_finsupp_of hM) eAdd
  have hH : Module.Finite ℤ ((res.complex.coinvariantsTensorObj M).homology k) :=
    module_finite_chainComplex_homology (res.complex.coinvariantsTensorObj M) k hX
  exact module_finite_of_linearEquiv hH (groupHomologyIso M k res).symm.toLinearEquiv

private def resAug {G : Type} [Group G] (res : ProjectiveResolution (Rep.trivial ℤ G ℤ))
    (H : Subgroup G) :
    (((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj res.complex) ⟶
      (ChainComplex.single₀ (Rep ℤ H)).obj (Rep.trivial ℤ H ℤ) :=
  ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map res.π ≫
    (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor H.subtype)
      (ComplexShape.down ℕ) 0).hom.app (Rep.trivial ℤ G ℤ) ≫
    (ChainComplex.single₀ (Rep ℤ H)).map (resTrivialIso ℤ H.subtype ℤ).hom

private theorem quasiIso_resAug {G : Type} [Group G]
    (res : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (H : Subgroup G) :
    QuasiIso (resAug res H) := by
  let F_H := (forget₂ (Rep ℤ H) (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let F_G := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let m1 := ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map res.π
  let m2 := (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor H.subtype)
      (ComplexShape.down ℕ) 0).hom.app (Rep.trivial ℤ G ℤ) ≫
    (ChainComplex.single₀ (Rep ℤ H)).map (resTrivialIso ℤ H.subtype ℤ).hom
  have hPiG : QuasiIso (F_G.map res.π) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep ℤ G) (ModuleCat ℤ))).mpr res.quasiIso
  have hEq1 : F_H.map m1 =
      (res.complex.repResForget₂Iso H.subtype).hom ≫ F_G.map res.π ≫
        (((ChainComplex.single₀ (Rep ℤ G)).obj (Rep.trivial ℤ G ℤ)).repResForget₂Iso
          H.subtype).inv := by
    ext n : 2
    simp [F_H, F_G, m1]
  have hQ1 : QuasiIso (F_H.map m1) := by
    rw [hEq1]
    have hComp1 := _root_.quasiIso_comp
      (res.complex.repResForget₂Iso H.subtype).hom (F_G.map res.π)
      (hφ := inferInstance) (hφ' := hPiG)
    simpa [Category.assoc] using _root_.quasiIso_comp
      ((res.complex.repResForget₂Iso H.subtype).hom ≫ F_G.map res.π)
      (((ChainComplex.single₀ (Rep ℤ G)).obj (Rep.trivial ℤ G ℤ)).repResForget₂Iso H.subtype).inv
      (hφ := hComp1) (hφ' := inferInstance)
  have : IsIso m2 := by
    dsimp only [m2]
    infer_instance
  exact _root_.quasiIso_comp m1 m2
    (hφ := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep ℤ H) (ModuleCat ℤ))).mp hQ1) (hφ' := inferInstance)

private theorem isHomologyFinGen_subgroup_of_fgFreeRes {G : Type} [Group G]
    (res : ProjectiveResolution (Rep.trivial ℤ G ℤ))
    (hfree : ∀ n : ℕ, ∃ r : ℕ, Nonempty (res.complex.X n ≅ Rep.free ℤ G (Fin r)))
    (H : Subgroup G) [H.FiniteIndex] : IsHomologyFinGen H := by
  let resH : ProjectiveResolution (Rep.trivial ℤ H ℤ) :=
    { complex := ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj res.complex
      projective := fun n ↦ by
        obtain ⟨r, ⟨iso⟩⟩ := hfree n
        exact Projective.of_iso
          (((Rep.resFunctor H.subtype).mapIso iso ≪≫ resFreeIso H r).symm) inferInstance
      π := resAug res H
      quasiIso := quasiIso_resAug res H }
  refine isHomologyFinGen_of_fgFreeRes resH fun n ↦ ?_
  obtain ⟨r, ⟨iso⟩⟩ := hfree n
  exact ⟨H.index * r, ⟨(Rep.resFunctor H.subtype).mapIso iso ≪≫ resFreeIso H r⟩⟩

/-! ### 4. All-Degree Homology Finite Generation for `GL_N(𝓞 F₀)` and `SL_N(𝓞 F₀)` -/

/-- **All-Degree Homology Finite Generation for `GL_N(𝓞 F₀)`** (`\label{thm:ph-ag-gl-fg}`): for
every number field `F₀` and rank `1 ≤ N`, `GL_N(𝓞 F₀)` has finitely generated group homology
`H_q(GL_N(𝓞 F₀), M)` in every degree `q : ℕ` for every finitely generated `ℤ[GL_N(𝓞 F₀)]`-module
`M`. -/
theorem isHomologyFinGen_gl (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    IsHomologyFinGen (GL (Fin N) (𝓞 F₀)) :=
  isHomologyFinGen_of_fgFreeRes (barFaceRes F₀ hN) (barFaceRes_exists_fgFree F₀ hN)

/-- **All-Degree `ArithHomology` Finite Generation** (`\label{thm:ph-ag-arith-fg}`): for every
number field `F₀`, rank `1 ≤ N`, and arbitrary degree `q : ℕ`, the integral arithmetic group
homology `ArithHomology F₀ N q` is finitely generated. -/
theorem addGroupFG_arithHomology_all (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (q : ℕ) : AddGroup.FG (ArithHomology F₀ N q) := by
  have hFin : Module.Finite ℤ (groupHomology (Rep.trivial ℤ (GL (Fin N) (𝓞 F₀)) ℤ) q) :=
    (isHomologyFinGen_gl F₀ hN).isTrivialHomologyFinGen q
  exact (prop_isFinitelyGeneratedMod_iff_addGroupFG _).mp
    ((prop_isFinitelyGeneratedMod_iff _).mpr hFin)

/-- **All-Degree Homology Finite Generation for `AugSL F₀ N`** (`\label{thm:ph-ag-augsl-fg}`): for
every number field `F₀` and rank `2 ≤ N`, the Dirichlet-unit augmented subgroup
`AugSL F₀ N ↪ GL_N(𝓞 F₀)` has finitely generated group homology in every degree. -/
theorem isHomologyFinGen_augSL (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN2 : 2 ≤ N) :
    IsHomologyFinGen (AugSL F₀ N) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hinj, _, hfinQ, _⟩ := augToGL_injective_and_quotient_le F₀ hN2
  let H := (augToGL F₀ N).range
  have : H.FiniteIndex := ⟨by
    rw [Subgroup.index_eq_card]
    have : Finite (GL (Fin N) (𝓞 F₀) ⧸ H) := hfinQ
    exact Nat.card_pos.ne'⟩
  have hH : IsHomologyFinGen H :=
    isHomologyFinGen_subgroup_of_fgFreeRes (barFaceRes F₀ hN1)
      (barFaceRes_exists_fgFree F₀ hN1) H
  let e : H ≃* AugSL F₀ N :=
    (MulEquiv.ofBijective (augToGL F₀ N).rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), (augToGL F₀ N).rangeRestrict_surjective⟩).symm
  exact (isHomologyFinGen_congr e).mp hH

/-- **All-Degree Integral Group Homology Finite Generation for `SL_N(𝓞 F₀)` (Module Form)**
(`\label{thm:ph-ag-sl-fg}`): for every number field `F₀`, rank `1 ≤ N`, and degree `q : ℕ`, the
integral group homology `H_q(SL_N(𝓞 F₀); ℤ)` is a finitely generated `ℤ`-module. -/
theorem module_finite_groupHomology_sl (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    Module.Finite ℤ
      (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) q) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have : Subsingleton (Matrix.SpecialLinearGroup (Fin 1) (𝓞 F₀)) := ⟨fun A B ↦ by
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i
      fin_cases j
      have hA : A.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using A.2
      have hB : B.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using B.2
      exact hA.trans hB.symm⟩
    have : Finite (Matrix.SpecialLinearGroup (Fin 1) (𝓞 F₀)) := Finite.of_subsingleton
    exact (isHomologyFinGen_of_finite _).isTrivialHomologyFinGen q
  · let SLN := Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)
    let U := Multiplicative (Fin (NumberField.Units.rank F₀) → ℤ)
    have hAug : Module.Finite ℤ (groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) q) :=
      (isHomologyFinGen_augSL F₀ hN2).isTrivialHomologyFinGen q
    let i : SLN →* AugSL F₀ N := MonoidHom.inl SLN U
    let p : AugSL F₀ N →* SLN := MonoidHom.fst SLN U
    let φi : Rep.trivial ℤ SLN ℤ ⟶ Rep.res i (Rep.trivial ℤ (AugSL F₀ N) ℤ) :=
      Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
    let φp : Rep.trivial ℤ (AugSL F₀ N) ℤ ⟶ Rep.res p (Rep.trivial ℤ SLN ℤ) :=
      Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
    let f : groupHomology (Rep.trivial ℤ SLN ℤ) q ⟶
        groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) q := groupHomology.map i φi q
    let g : groupHomology (Rep.trivial ℤ (AugSL F₀ N) ℤ) q ⟶
        groupHomology (Rep.trivial ℤ SLN ℤ) q := groupHomology.map p φp q
    have hfg : f ≫ g = 𝟙 _ := by
      dsimp only [f, g]
      rw [← groupHomology.map_comp]
      exact (groupHomology.map_congr (show p.comp i = MonoidHom.id SLN from rfl) rfl q).trans
        (groupHomology.map_id (A := Rep.trivial ℤ SLN ℤ) (n := q))
    have : Epi g := epi_of_epi_fac hfg
    exact (prop_isFinitelyGeneratedMod_iff _).mp
      (isFinitelyGeneratedMod.prop_of_epi g ((prop_isFinitelyGeneratedMod_iff _).mpr hAug))

/-- **All-Degree Integral Group Homology Finite Generation for `SL_N(𝓞 F₀)` (`AddGroup.FG` Form)**
(`\label{thm:ph-ag-sl-fg}`): for every number field `F₀`, rank `1 ≤ N`, and degree `q : ℕ`,
`H_q(SL_N(𝓞 F₀); ℤ)` is a finitely generated abelian group. -/
theorem addGroupFG_groupHomology_sl (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    AddGroup.FG
      (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) q) :=
  (prop_isFinitelyGeneratedMod_iff_addGroupFG _).mp
    ((prop_isFinitelyGeneratedMod_iff _).mpr (module_finite_groupHomology_sl F₀ hN q))

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArithmeticGroupHomology
