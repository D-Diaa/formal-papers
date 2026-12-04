/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Universal Quotient Bundle on the Flag Bundle Tower

Constructs the universal rank-`m` quotient bundle `Q_m` on `(flagStage E₀ m).scheme` together with
its epimorphism `π_m^* E₀ ↠ Q_m` and its line-bundle filtration by the tautological line bundles
`(flagStage E₀ m).tautLine i.rev`.

## Main declarations

* `exists_flagQuot`: existence of the universal rank-`m` quotient bundle `Q_m` on
  `(flagStage E₀ m).scheme` with epimorphism `π_m^* E₀ ↠ Q_m` and line-bundle filtration by
  `(flagStage E₀ m).tautLine i.rev`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
open scoped ZeroObject

namespace AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish

universe u

section FlagQuotient

variable {X : Scheme.{u}}

private lemma abelian_third_iso {Y : Scheme.{u}}
    {S₁ S₂ : ShortComplex Y.Modules} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (hMid : S₂.X₂ = S₁.X₁) [S₁.X₂.IsQuasicoherent] [S₂.X₁.IsQuasicoherent] :
    ∃ (Q' : Y.Modules) (_ : S₁.X₂ ⟶ Q') (_ : Q'.IsQuasicoherent)
      (Sbig : ShortComplex Y.Modules) (Sext : ShortComplex Y.Modules),
      Sbig.ShortExact ∧ Sbig.X₁ = S₂.X₁ ∧ Sbig.X₂ = S₁.X₂ ∧ Sbig.X₃ = Q' ∧
      Sext.ShortExact ∧ Sext.X₁ = S₂.X₃ ∧ Sext.X₂ = Q' ∧ Sext.X₃ = S₁.X₃ := by
  have := hS₁.mono_f
  have := hS₁.epi_g
  have := hS₂.mono_f
  have := hS₂.epi_g
  let ι : S₂.X₁ ⟶ S₁.X₂ := S₂.f ≫ (eqToIso hMid).hom ≫ S₁.f
  have hι_mono : Mono ι := mono_comp S₂.f ((eqToIso hMid).hom ≫ S₁.f)
  let Q' : Y.Modules := cokernel ι
  have hQ' : Q'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel ι
  let q' : S₁.X₂ ⟶ Q' := cokernel.π ι
  let Sbig : ShortComplex Y.Modules := ShortComplex.mk ι q' (cokernel.condition ι)
  have hSbig : Sbig.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel Sbig (cokernelIsCokernel ι))
      hι_mono inferInstance
  let α : S₂.X₃ ⟶ Q' :=
    (CokernelCofork.IsColimit.desc' hS₂.gIsCokernel ((eqToIso hMid).hom ≫ S₁.f ≫ q')
      (by simp only [← Category.assoc]; exact cokernel.condition ι)).1
  have hα : S₂.g ≫ α = (eqToIso hMid).hom ≫ S₁.f ≫ q' :=
    (CokernelCofork.IsColimit.desc' hS₂.gIsCokernel ((eqToIso hMid).hom ≫ S₁.f ≫ q') _).2
  let β : Q' ⟶ S₁.X₃ :=
    cokernel.desc ι S₁.g (by simp only [ι, Category.assoc, S₁.zero, comp_zero])
  have hβ : q' ≫ β = S₁.g := cokernel.π_desc ι S₁.g _
  have hαβ : α ≫ β = 0 := by
    rw [← cancel_epi S₂.g, comp_zero, ← Category.assoc, hα, Category.assoc, Category.assoc, hβ,
      S₁.zero, comp_zero]
  have hβ_epi : Epi β := epi_of_epi_fac hβ
  let fMid : S₂.X₂ ⟶ S₁.X₂ := (eqToIso hMid).hom ≫ S₁.f
  have hfMid_mono : Mono fMid := mono_comp (eqToIso hMid).hom S₁.f
  have hcomm : fMid ≫ q' = S₂.g ≫ α := by
    simp only [fMid, Category.assoc]
    exact hα.symm
  have hpo : IsColimit (PushoutCocone.mk q' α hcomm) := by
    have hιs : ∀ (s : PushoutCocone fMid S₂.g), ι ≫ s.inl = 0 := fun s ↦ by
      have h1 : ι ≫ s.inl = S₂.f ≫ fMid ≫ s.inl := by simp [ι, fMid, Category.assoc]
      rw [h1, s.condition, ← Category.assoc, S₂.zero, zero_comp]
    exact PushoutCocone.IsColimit.mk hcomm (fun s ↦ cokernel.desc ι s.inl (hιs s))
      (fun s ↦ cokernel.π_desc ι s.inl _)
      (fun s ↦ by
        rw [← cancel_epi S₂.g, ← Category.assoc, hα]
        calc (eqToIso hMid).hom ≫ S₁.f ≫ q' ≫ cokernel.desc ι s.inl (hιs s)
            = fMid ≫ (q' ≫ cokernel.desc ι s.inl (hιs s)) := by simp [fMid, Category.assoc]
          _ = fMid ≫ s.inl := by rw [cokernel.π_desc]
          _ = S₂.g ≫ s.inr := s.condition)
      (fun s m hm _ ↦ (cancel_epi q').mp (by rw [hm, cokernel.π_desc]))
  have hα_mono : Mono α := Abelian.mono_inr_of_isColimit fMid S₂.g hpo
  let Sext : ShortComplex Y.Modules := ShortComplex.mk α β hαβ
  have hSext_coker : IsColimit (CokernelCofork.ofπ β hαβ) := by
    have hcond : ∀ {Z : Y.Modules} (t : Q' ⟶ Z), α ≫ t = 0 → S₁.f ≫ q' ≫ t = 0 := fun t ht ↦ by
      rw [← cancel_epi (eqToIso hMid).hom, comp_zero, ← Category.assoc, ← Category.assoc]
      calc (((eqToIso hMid).hom ≫ S₁.f) ≫ q') ≫ t
          = ((eqToIso hMid).hom ≫ S₁.f ≫ q') ≫ t := by simp only [Category.assoc]
        _ = (S₂.g ≫ α) ≫ t := by rw [hα]
        _ = S₂.g ≫ (α ≫ t) := Category.assoc _ _ _
        _ = 0 := by rw [ht, comp_zero]
    exact CokernelCofork.IsColimit.ofπ β hαβ
      (fun t ht ↦ (CokernelCofork.IsColimit.desc' hS₁.gIsCokernel (q' ≫ t) (hcond t ht)).1)
      (fun t ht ↦ by
        rw [← cancel_epi q', ← Category.assoc, hβ]
        exact (CokernelCofork.IsColimit.desc' hS₁.gIsCokernel (q' ≫ t) (hcond t ht)).2)
      (fun t ht m hm ↦ by
        rw [← cancel_epi β, hm, ← cancel_epi q', ← Category.assoc, hβ]
        exact (CokernelCofork.IsColimit.desc' hS₁.gIsCokernel (q' ≫ t) (hcond t ht)).2.symm)
  have hSext : Sext.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel Sext hSext_coker)
      hα_mono hβ_epi
  exact ⟨Q', q', hQ', Sbig, Sext, hSbig, rfl, rfl, rfl, hSext, rfl, rfl, rfl⟩

private lemma exists_flagChainQuot (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (Q : (flagStage E₀ m).scheme.Modules) (S : ShortComplex (flagStage E₀ m).scheme.Modules),
        S.ShortExact ∧
          S.X₁ = (flagKernelChain E₀ m ⟨k, Nat.lt_succ_of_le hk⟩).obj ∧
          S.X₂ = (flagKernelChain E₀ m 0).obj ∧
          S.X₃ = Q ∧
          HasLineBundleFiltration (flagStage E₀ m).scheme k Q
            (fun i ↦ (flagStage E₀ m).tautLine ⟨k - 1 - i.1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    let K0 := (flagKernelChain E₀ m 0).obj
    let Z : (flagStage E₀ m).scheme.Modules := 0
    have hZ : IsZero Z := Limits.isZero_zero _
    let S : ShortComplex (flagStage E₀ m).scheme.Modules :=
      ShortComplex.mk (𝟙 K0) (0 : K0 ⟶ Z) (by simp)
    have hS : S.ShortExact :=
      ShortComplex.Splitting.shortExact
        { r := 𝟙 K0, s := 0, f_r := Category.id_comp _, s_g := hZ.eq_of_tgt _ _,
          id := by simp [S] }
    exact ⟨Z, S, hS, rfl, rfl, rfl, HasLineBundleFiltration.zero hZ _⟩
  | succ k ihk =>
    intro hk
    obtain ⟨Qk, Sk, hSk, hSk1, hSk2, hSk3, hFiltk⟩ := ihk (Nat.le_of_succ_le hk)
    let jIdx : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
    obtain ⟨Sstep, hSstep, hSt1, hSt2, hSt3⟩ := flagKernelChain_shortExact E₀ m jIdx
    have hQ0 : Sk.X₂.IsQuasicoherent := by
      rw [hSk2]
      let F : _root_.SheafOfModules (flagStage E₀ m).scheme.ringCatSheaf :=
        (flagKernelChain E₀ m 0).obj
      have : F.IsLocallyFree := (flagKernelChain E₀ m 0).property.1
      exact inferInstanceAs F.IsQuasicoherent
    have hQk1 : Sstep.X₁.IsQuasicoherent := by
      rw [hSt1]
      let F : _root_.SheafOfModules (flagStage E₀ m).scheme.ringCatSheaf :=
        (flagKernelChain E₀ m jIdx.succ).obj
      have : F.IsLocallyFree := (flagKernelChain E₀ m jIdx.succ).property.1
      exact inferInstanceAs F.IsQuasicoherent
    have hMid : Sstep.X₂ = Sk.X₁ := hSt2.trans hSk1.symm
    obtain ⟨Q', _, hQ', Sbig, Sext, hSbig, hB1, hB2, hB3, hSext, hE1, hE2, hE3⟩ :=
      abelian_third_iso hSk hSstep hMid
    have hSextQ : Sext.X₂.IsQuasicoherent := hE2.symm ▸ hQ'
    have hL1 : HasLineBundleFiltration (flagStage E₀ m).scheme 1 Sext.X₁
        (fun _ ↦ (flagStage E₀ m).tautLine jIdx) :=
      (hE1.trans hSt3).symm ▸ HasLineBundleFiltration.singleton _
    have hLk : HasLineBundleFiltration (flagStage E₀ m).scheme k Sext.X₃
        (fun i ↦ (flagStage E₀ m).tautLine ⟨k - 1 - i.1, by omega⟩) :=
      (hE3.trans hSk3).symm ▸ hFiltk
    have hExt := hL1.extension hSext hLk
    have hCast := hExt.cast_eq (Nat.add_comm 1 k)
    have hLfun : (fun i : Fin (k + 1) ↦
        (Fin.append (fun _ : Fin 1 ↦ (flagStage E₀ m).tautLine jIdx)
          (fun i : Fin k ↦ (flagStage E₀ m).tautLine ⟨k - 1 - i.1, by omega⟩))
          (Fin.cast (Nat.add_comm 1 k).symm i)) =
        (fun i : Fin (k + 1) ↦ (flagStage E₀ m).tautLine ⟨k + 1 - 1 - i.1, by omega⟩) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        have h0 : Fin.cast (Nat.add_comm 1 k).symm (0 : Fin (k + 1)) =
            Fin.castAdd k (0 : Fin 1) := by ext; rfl
        rw [h0, Fin.append_left]
        congr 1
      | succ r =>
        have hs : Fin.cast (Nat.add_comm 1 k).symm r.succ = Fin.natAdd 1 r := by
          ext; simp [Nat.add_comm]
        rw [hs, Fin.append_right]
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
    refine ⟨Q', Sbig, hSbig, hB1.trans hSt1, hB2.trans hSk2, hB3, ?_⟩
    rw [hE2] at hCast
    rw [← hLfun]
    exact hCast

/-- The universal rank-`m` quotient bundle `Q_m` on `Y_m = (flagStage E₀ m).scheme` with
epimorphism `π_m^* E₀ ↠ Q_m` and line-bundle filtration by `tautLine i.rev`. -/
theorem exists_flagQuot (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) :
    ∃ (Q : FiniteLocallyFreeSheaf (flagStage E₀ m).scheme)
      (q : (FiniteLocallyFreeSheaf.pullback (flagStage E₀ m).proj).obj E₀ ⟶ Q),
      Epi q.hom ∧
      HasLineBundleFiltration (flagStage E₀ m).scheme m Q.obj
        (fun i ↦ (flagStage E₀ m).tautLine i.rev) ∧
      ∀ y : (flagStage E₀ m).scheme, Q.rank y = m := by
  obtain ⟨Qobj, S, hS, _, hS2, hS3, hFilt⟩ := exists_flagChainQuot E₀ m m le_rfl
  have hFilt' : HasLineBundleFiltration (flagStage E₀ m).scheme m Qobj
      (fun i ↦ (flagStage E₀ m).tautLine i.rev) := by
    have hfun : (fun i : Fin m ↦ (flagStage E₀ m).tautLine ⟨m - 1 - i.1, by omega⟩) =
        (fun i : Fin m ↦ (flagStage E₀ m).tautLine i.rev) := by
      funext i
      congr 1
      ext
      simp [Fin.rev]
      omega
    rw [← hfun]
    exact hFilt
  obtain ⟨hflf, hrank⟩ := hFilt'.isFiniteLocallyFree_and_rank
  let Q : FiniteLocallyFreeSheaf (flagStage E₀ m).scheme := ⟨Qobj, hflf⟩
  let e0 : ((FiniteLocallyFreeSheaf.pullback (flagStage E₀ m).proj).obj E₀).obj ≅ S.X₂ :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
      (flagKernelChainZeroIso E₀ m).symm ≪≫ (eqToIso hS2).symm
  let qHom : ((FiniteLocallyFreeSheaf.pullback (flagStage E₀ m).proj).obj E₀).obj ⟶ Q.obj :=
    e0.hom ≫ S.g ≫ (eqToIso hS3).hom
  let q : (FiniteLocallyFreeSheaf.pullback (flagStage E₀ m).proj).obj E₀ ⟶ Q :=
    ObjectProperty.homMk qHom
  have := hS.epi_g
  have hqEpi : Epi q.hom := by
    change Epi (e0.hom ≫ S.g ≫ (eqToIso hS3).hom)
    exact epi_comp e0.hom (S.g ≫ (eqToIso hS3).hom)
  exact ⟨Q, q, hqEpi, hFilt', hrank⟩

end FlagQuotient

end AlgebraicGeometry.BrillNoetherModuli.FlagBundleVanish
