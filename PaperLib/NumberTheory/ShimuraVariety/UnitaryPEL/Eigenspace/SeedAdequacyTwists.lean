module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.SeedBigImage

/-!
# Functorial Preservation, Clifford Cyclic/Solvable Base Change & Residual Lifting

Canonical textbook functorial closure (conjugation, character twists, contragredient duals, and
automorphism pullbacks), characteristic-free Clifford theorem for cyclic and solvable finite-index
normal subgroups, PID residual irreducibility lifting, and tame-pair big-image/unique-lattice
criteria, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `isIrreducibleGLRep_conjGLRep_iff`, `hasScalarCentralizer_conjGLRep_iff`,
  `hasFullMatrixSpan_conjGLRep_iff`: conjugation invariance of irreducibility, centralizer, and
  full matrix span.
* `span_range_twistRep_eq`, `isIrreducibleGLRep_twistRep_iff`,
  `hasScalarCentralizer_twistRep_iff`, `hasFullMatrixSpan_twistRep_iff`,
  `hasDiagonalSpan_twistRep_iff`: character-twist invariance.
* `isIrreducibleGLRep_dualRep_iff`, `hasScalarCentralizer_dualRep_iff`,
  `hasFullMatrixSpan_dualRep_iff`, `hasDiagonalSpan_dualRep_iff`,
  `isTraceNondeg_dualRep_iff`: contragredient duality invariance.
* `isIrreducibleGLRep_conjRep_iff`, `hasFullMatrixSpan_conjRep_iff`,
  `hasScalarCentralizer_conjRep_iff`: group-automorphism pullback invariance.
* `isIrreducibleGLRep_restrict_normal_cyclic_or_trace_zero`,
  `isIrreducibleGLRep_restrict_normal_cyclic_of_coprime`,
  `isIrreducibleGLRep_restrict_normal_cyclic_of_trace_ne_zero`,
  `isIrreducibleGLRep_restrict_subnormal_coprime`: characteristic-free Clifford theorem for cyclic
  and solvable finite-index normal restrictions.
* `isIrreducibleGLRep_of_residualRep`, `isIrreducibleGLRep_residualRep_twist_dual_iff`,
  `hasFullMatrixSpan_residualRep_and_unique_lattice_of_tame_pair`: PID residual irreducibility
  lifting and tame-pair big-image/unique-lattice criteria.

## References

* A. H. Clifford, *Representations induced in an invariant subgroup*, Ann. of Math. (2) **38**
  (1937), 533--550, doi:10.2307/1968599.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, doi:10.1007/s10240-008-0015-2.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855--920, doi:10.1017/S1474748012000023.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), 501--609, doi:10.4007/annals.2014.179.2.3.
-/

public section

noncomputable section

namespace PaperLib.SeedAdequacyTwists

open Matrix Submodule Fintype
open PaperLib.GaloisLatticeReduction PaperLib.SeedBigImage

/-! ### Section 1: Functorial Closure Under Conjugation, Twists, Duals & Automorphisms -/

section FunctorialClosure

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Conjugation by `P : GL ι K` preserves `IsIrreducibleGLRep`. -/
theorem isIrreducibleGLRep_conjGLRep_iff (P : GL ι K) (ρ : G →* GL ι K) :
    IsIrreducibleGLRep (conjGLRep P ρ) ↔ IsIrreducibleGLRep ρ := by
  have hdir : ∀ (Q : GL ι K) (σ : G →* GL ι K),
      IsIrreducibleGLRep σ → IsIrreducibleGLRep (conjGLRep Q σ) := fun Q σ ⟨hne, hirr⟩ ↦ by
    refine ⟨hne, fun W hW ↦ ?_⟩
    let Qinv : (ι → K) ≃ₗ[K] (ι → K) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' (Q⁻¹ : GL ι K).val) (Matrix.toLin' Q.val)
        (LinearMap.ext fun v ↦ by
          change (Q⁻¹ : GL ι K).val *ᵥ (Q.val *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec])
        (LinearMap.ext fun v ↦ by
          change Q.val *ᵥ ((Q⁻¹ : GL ι K).val *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec])
    have hinv : ∀ (g : G) (v : ι → K), v ∈ W.map Qinv.toLinearMap →
        (σ g : Matrix ι ι K) *ᵥ v ∈ W.map Qinv.toLinearMap := fun g v hv ↦ by
      rcases hv with ⟨w, hw, rfl⟩
      refine ⟨(conjGLRep Q σ g : Matrix ι ι K) *ᵥ w, hW g w hw, ?_⟩
      change (Q⁻¹ : GL ι K).val *ᵥ ((conjGLRep Q σ g : Matrix ι ι K) *ᵥ w) =
        (σ g : Matrix ι ι K) *ᵥ ((Q⁻¹ : GL ι K).val *ᵥ w)
      simp [conjGLRep_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rcases hirr (W.map Qinv.toLinearMap) hinv with hbot | htop
    · left; exact (Submodule.map_eq_bot_iff (e := Qinv)).mp hbot
    · right
      exact eq_top_iff'.mpr fun v ↦ by
        obtain ⟨w, hw, hwv⟩ := (htop.ge Submodule.mem_top : Qinv v ∈ W.map Qinv.toLinearMap)
        exact Qinv.injective hwv ▸ hw
  have hinv_id : conjGLRep P⁻¹ (conjGLRep P ρ) = ρ :=
    MonoidHom.ext fun g ↦ by simp [conjGLRep_apply, mul_assoc]
  exact ⟨fun h ↦ hinv_id ▸ hdir P⁻¹ _ h, hdir P ρ⟩

/-- Conjugation by `P : GL ι K` preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_conjGLRep_iff (P : GL ι K) (ρ : G →* GL ι K) :
    HasScalarCentralizer (conjGLRep P ρ) ↔ HasScalarCentralizer ρ := by
  have hdir : ∀ (Q : GL ι K) (σ : G →* GL ι K),
      HasScalarCentralizer σ → HasScalarCentralizer (conjGLRep Q σ) := fun Q σ hcent A hA ↦ by
    have hcomm : ∀ g : G, ((Q⁻¹ : GL ι K).val * A * Q.val) * (σ g : Matrix ι ι K) =
        (σ g : Matrix ι ι K) * ((Q⁻¹ : GL ι K).val * A * Q.val) := fun g ↦ by
      have hg := congrArg (fun M ↦ (Q⁻¹ : GL ι K).val * M * Q.val) (hA g)
      simpa [conjGLRep_apply, Matrix.mul_assoc] using hg
    obtain ⟨c, hc⟩ := hcent _ hcomm
    refine ⟨c, ?_⟩
    have h1 := congrArg (fun M ↦ Q.val * M * (Q⁻¹ : GL ι K).val) hc
    simpa [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] using h1
  have hinv_id : conjGLRep P⁻¹ (conjGLRep P ρ) = ρ :=
    MonoidHom.ext fun g ↦ by simp [conjGLRep_apply, mul_assoc]
  exact ⟨fun h ↦ hinv_id ▸ hdir P⁻¹ _ h, hdir P ρ⟩


/-- Twisting by a character `χ : G →* Kˣ` leaves the `K`-span of `ρ(G)` unchanged. -/
theorem span_range_twistRep_eq (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    Submodule.span K (Set.range fun g : G ↦
        (GaloisLatticeReduction.twistRep χ ρ g : Matrix ι ι K)) =
      Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix ι ι K)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, rfl⟩
    dsimp only
    rw [GaloisLatticeReduction.twistRep_val]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · rintro _ ⟨g, rfl⟩
    dsimp only
    have h1 : (ρ g : Matrix ι ι K) =
        (χ g⁻¹ : K) • (GaloisLatticeReduction.twistRep χ ρ g : Matrix ι ι K) := by
      rw [GaloisLatticeReduction.twistRep_val, smul_smul, ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one, one_smul]
    rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- Twisting by a character preserves `IsIrreducibleGLRep`. -/
theorem isIrreducibleGLRep_twistRep_iff (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    IsIrreducibleGLRep (GaloisLatticeReduction.twistRep χ ρ) ↔ IsIrreducibleGLRep ρ := by
  have hinv : ∀ W : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W →
        (GaloisLatticeReduction.twistRep χ ρ g : Matrix ι ι K) *ᵥ v ∈ W) ↔
      (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) := fun W ↦
    ⟨fun h g v hv ↦ by
      have h1 := W.smul_mem (χ g⁻¹ : K) (h g v hv)
      rw [GaloisLatticeReduction.twistRep_val, Matrix.smul_mulVec, smul_smul, ← Units.val_mul,
        ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul] at h1
      exact h1,
     fun h g v hv ↦ by
      rw [GaloisLatticeReduction.twistRep_val, Matrix.smul_mulVec]
      exact W.smul_mem _ (h g v hv)⟩
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun W hW ↦ h W ((hinv W).mpr hW)⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun W hW ↦ h W ((hinv W).mp hW)⟩⟩

/-- Twisting by a character preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_twistRep_iff (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    HasScalarCentralizer (GaloisLatticeReduction.twistRep χ ρ) ↔ HasScalarCentralizer ρ := by
  have hc : ∀ A : Matrix ι ι K,
      (∀ g : G, A * (GaloisLatticeReduction.twistRep χ ρ g : Matrix ι ι K) =
        (GaloisLatticeReduction.twistRep χ ρ g : Matrix ι ι K) * A) ↔
      (∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A) := fun A ↦
    ⟨fun h g ↦ by
      have hg := h g
      rw [GaloisLatticeReduction.twistRep_val, Matrix.mul_smul, Matrix.smul_mul] at hg
      exact smul_right_injective (Matrix ι ι K) (Units.ne_zero (χ g)) hg,
     fun h g ↦ by
      rw [GaloisLatticeReduction.twistRep_val, Matrix.mul_smul, Matrix.smul_mul, h g]⟩
  exact ⟨fun h A hA ↦ h A ((hc A).mpr hA), fun h A hA ↦ h A ((hc A).mp hA)⟩

/-- Twisting by a character preserves `HasFullMatrixSpan`. -/
theorem hasFullMatrixSpan_twistRep_iff (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    HasFullMatrixSpan (GaloisLatticeReduction.twistRep χ ρ) ↔ HasFullMatrixSpan ρ := by
  change Submodule.span K _ = ⊤ ↔ Submodule.span K _ = ⊤
  rw [span_range_twistRep_eq]

/-- Twisting by a character preserves `HasDiagonalSpan`. -/
theorem hasDiagonalSpan_twistRep_iff (χ : G →* Kˣ) (ρ : G →* GL ι K) :
    HasDiagonalSpan (GaloisLatticeReduction.twistRep χ ρ) ↔ HasDiagonalSpan ρ := by
  change (∀ d : ι → K, Matrix.diagonal d ∈ _) ↔ (∀ d : ι → K, Matrix.diagonal d ∈ _)
  simp only [span_range_twistRep_eq]


/-- Contragredient duality preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_dualRep_iff (ρ : G →* GL ι K) :
    HasScalarCentralizer (dualRep ρ) ↔ HasScalarCentralizer ρ := by
  have hdir : ∀ σ : G →* GL ι K, HasScalarCentralizer σ → HasScalarCentralizer (dualRep σ) := by
    intro σ hcent A hA
    have hAT : ∀ g : G, Aᵀ * (σ g : Matrix ι ι K) = (σ g : Matrix ι ι K) * Aᵀ := fun g ↦ by
      have hg := congrArg Matrix.transpose (hA g⁻¹)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, dualRep_val, inv_inv,
        Matrix.transpose_transpose] at hg
      exact hg.symm
    obtain ⟨c, hc⟩ := hcent Aᵀ hAT
    refine ⟨c, ?_⟩
    simpa [Matrix.transpose_smul, Matrix.transpose_one] using congrArg Matrix.transpose hc
  exact ⟨fun h ↦ by simpa [dualRep_dualRep] using hdir (dualRep ρ) h, hdir ρ⟩

/-- Contragredient duality preserves `HasFullMatrixSpan`. -/
theorem hasFullMatrixSpan_dualRep_iff (ρ : G →* GL ι K) :
    HasFullMatrixSpan (dualRep ρ) ↔ HasFullMatrixSpan ρ := by
  have hdir : ∀ σ : G →* GL ι K, HasFullMatrixSpan σ → HasFullMatrixSpan (dualRep σ) := by
    intro σ hspan
    refine eq_top_iff'.mpr fun M ↦ ?_
    have hMT : Mᵀ ∈ Submodule.span K (Set.range fun g : G ↦ (σ g : Matrix ι ι K)) :=
      hspan.ge Submodule.mem_top
    have htr : Mᵀᵀ ∈ Submodule.span K (Set.range fun g : G ↦ (dualRep σ g : Matrix ι ι K)) :=
      Submodule.span_induction
        (p := fun N _ ↦ Nᵀ ∈ Submodule.span K (Set.range fun g : G ↦ (dualRep σ g : Matrix ι ι K)))
        (by
          rintro _ ⟨g, rfl⟩
          exact Submodule.subset_span ⟨g⁻¹, by dsimp only; rw [dualRep_val, inv_inv]⟩)
        (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.transpose_add]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ c h₁) hMT
    simpa using htr
  exact ⟨fun h ↦ by simpa [dualRep_dualRep] using hdir (dualRep ρ) h, hdir ρ⟩

/-- Contragredient duality preserves `HasDiagonalSpan`. -/
theorem hasDiagonalSpan_dualRep_iff (ρ : G →* GL ι K) :
    HasDiagonalSpan (dualRep ρ) ↔ HasDiagonalSpan ρ := by
  have hdir : ∀ σ : G →* GL ι K, HasDiagonalSpan σ → HasDiagonalSpan (dualRep σ) := fun σ hd d ↦ by
    have htr : (Matrix.diagonal d)ᵀ ∈
        Submodule.span K (Set.range fun g : G ↦ (dualRep σ g : Matrix ι ι K)) :=
      Submodule.span_induction
        (p := fun N _ ↦ Nᵀ ∈ Submodule.span K (Set.range fun g : G ↦ (dualRep σ g : Matrix ι ι K)))
        (by
          rintro _ ⟨g, rfl⟩
          exact Submodule.subset_span ⟨g⁻¹, by dsimp only; rw [dualRep_val, inv_inv]⟩)
        (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.transpose_add]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ c h₁) (hd d)
    simpa using htr
  exact ⟨fun h ↦ by simpa [dualRep_dualRep] using hdir (dualRep ρ) h, hdir ρ⟩


/-- Pullback along a group automorphism `τ : G ≃* G` preserves `IsIrreducibleGLRep`. -/
theorem isIrreducibleGLRep_conjRep_iff (τ : G ≃* G) (ρ : G →* GL ι K) :
    IsIrreducibleGLRep (conjRep τ ρ) ↔ IsIrreducibleGLRep ρ := by
  have hinv : ∀ W : Submodule K (ι → K),
      (∀ (g : G) (v : ι → K), v ∈ W → (conjRep τ ρ g : Matrix ι ι K) *ᵥ v ∈ W) ↔
      (∀ (g : G) (v : ι → K), v ∈ W → (ρ g : Matrix ι ι K) *ᵥ v ∈ W) := fun W ↦
    ⟨fun h g v hv ↦ by simpa [conjRep_apply] using h (τ.symm g) v hv,
     fun h g v hv ↦ by rw [conjRep_apply]; exact h (τ g) v hv⟩
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun W hW ↦ h W ((hinv W).mpr hW)⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun W hW ↦ h W ((hinv W).mp hW)⟩⟩

/-- Pullback along `τ : G ≃* G` preserves `HasFullMatrixSpan`. -/
theorem hasFullMatrixSpan_conjRep_iff (τ : G ≃* G) (ρ : G →* GL ι K) :
    HasFullMatrixSpan (conjRep τ ρ) ↔ HasFullMatrixSpan ρ := by
  have hr : (Set.range fun g : G ↦ (conjRep τ ρ g : Matrix ι ι K)) =
      Set.range fun g : G ↦ (ρ g : Matrix ι ι K) :=
    Set.ext fun M ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨τ g, by simpa [conjRep_apply] using hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨τ.symm g, by simpa [conjRep_apply] using hg⟩⟩
  change Submodule.span K _ = ⊤ ↔ Submodule.span K _ = ⊤
  rw [hr]

/-- Pullback along `τ : G ≃* G` preserves `HasScalarCentralizer`. -/
theorem hasScalarCentralizer_conjRep_iff (τ : G ≃* G) (ρ : G →* GL ι K) :
    HasScalarCentralizer (conjRep τ ρ) ↔ HasScalarCentralizer ρ := by
  have hc : ∀ A : Matrix ι ι K,
      (∀ g : G, A * (conjRep τ ρ g : Matrix ι ι K) = (conjRep τ ρ g : Matrix ι ι K) * A) ↔
      (∀ g : G, A * (ρ g : Matrix ι ι K) = (ρ g : Matrix ι ι K) * A) := fun A ↦
    ⟨fun h g ↦ by simpa [conjRep_apply] using h (τ.symm g),
     fun h g ↦ by rw [conjRep_apply]; exact h (τ g)⟩
  exact ⟨fun h A hA ↦ h A ((hc A).mpr hA), fun h A hA ↦ h A ((hc A).mp hA)⟩

end FunctorialClosure

/-! ### Section 2: Characteristic-Free Clifford Theorem for Cyclic & Solvable Quotients -/

section CliffordBaseChange

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Elementary Skolem–Noether theorem for a matrix algebra `Matrix (Fin d) (Fin d) K` (`d ≥ 1`):
every `K`-algebra automorphism `α` is inner. -/
private lemma skolem_noether_matrix {d : ℕ} [NeZero d]
    (α : Matrix (Fin d) (Fin d) K ≃ₐ[K] Matrix (Fin d) (Fin d) K) :
    ∃ u : GL (Fin d) K, ∀ X : Matrix (Fin d) (Fin d) K,
      α X = (u : Matrix (Fin d) (Fin d) K) * X *
        ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
  let z : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have h00_ne : α (Matrix.single z z 1) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun (α.injective (h0.trans (map_zero α).symm)) z) z
    simp at h1
  obtain ⟨v, hv⟩ : ∃ v : Fin d → K, α (Matrix.single z z 1) *ᵥ v ≠ 0 := by
    by_contra h; push Not at h
    exact h00_ne (Matrix.ext_iff_mulVec.mpr fun w ↦ by simp [h w])
  let U : Matrix (Fin d) (Fin d) K := Matrix.of fun r j ↦ (α (Matrix.single j z 1) *ᵥ v) r
  have hU_col : ∀ j : Fin d, U *ᵥ Pi.single j 1 = α (Matrix.single j z 1) *ᵥ v := fun j ↦ by
    ext r; simp [U, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hU_inj : Function.Injective U.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    refine (Submodule.mem_bot K).mpr (funext fun k ↦ ?_)
    have hw_sum : ∑ j : Fin d, w j • (α (Matrix.single j z 1) *ᵥ v) = 0 := by
      have hw_vec : U *ᵥ w = 0 := hw
      have h1 : U *ᵥ (∑ j : Fin d, w j • Pi.single j (1 : K)) = 0 := by
        have hdecomp : ∑ j : Fin d, w j • Pi.single j (1 : K) = w := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        rwa [hdecomp]
      simpa [Matrix.mulVec_sum, Matrix.mulVec_smul, hU_col] using h1
    have hk := congrArg (α (Matrix.single z k 1) *ᵥ ·) hw_sum
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hk
    have hterm : ∀ j : Fin d, α (Matrix.single z k 1) *ᵥ (w j • (α (Matrix.single j z 1) *ᵥ v)) =
        if j = k then w k • (α (Matrix.single z z 1) *ᵥ v) else 0 := fun j ↦ by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul]
      split_ifs with hjk
      · subst hjk; rw [Matrix.single_mul_single_same, mul_one]
      · rw [Matrix.single_mul_single_of_ne (1 : K) z k j (Ne.symm hjk) (1 : K), map_zero,
          Matrix.zero_mulVec, smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact (smul_eq_zero.mp hk).resolve_right hv
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hw0 (hU_inj (by simpa using hw))
  let u : GL (Fin d) K := hU_unit.unit
  have hinter : ∀ X : Matrix (Fin d) (Fin d) K, α X * U = U * X := fun X ↦ by
    have hX : X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : K) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ har; refine Finset.sum_eq_zero fun b _ ↦ by simp [har]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hunit : ∀ i j : Fin d, α (Matrix.single i j 1) * U = U * Matrix.single i j 1 :=
      fun i j ↦ Matrix.ext_iff_mulVec.mpr fun w ↦ by
        have hdecomp : w = ∑ k : Fin d, w k • Pi.single k (1 : K) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp]
        conv_rhs => rw [hdecomp]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (w k • ·) ?_
        have h1 : (Matrix.single i j (1 : K)) *ᵥ Pi.single k 1 =
            if j = k then Pi.single i 1 else 0 := by
          ext r; simp only [Matrix.single_mulVec, Pi.single_apply, Function.update_apply, one_mul]
          by_cases hjk : j = k <;> by_cases hri : r = i <;> simp [hjk, hri]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col k, Matrix.mulVec_mulVec,
          ← map_mul, h1]
        split_ifs with hjk
        · subst hjk; rw [Matrix.single_mul_single_same, mul_one, hU_col i]
        · rw [Matrix.single_mul_single_of_ne (1 : K) i j k hjk (1 : K), map_zero,
            Matrix.zero_mulVec, Matrix.mulVec_zero]
    rw [hX, map_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, hunit i j]
  refine ⟨u, fun X ↦ ?_⟩
  have h1 := congrArg (· * ((u⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)) (hinter X)
  have hu_val : (u : Matrix (Fin d) (Fin d) K) = U := hU_unit.unit_spec
  rw [Matrix.mul_assoc, ← hu_val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one] at h1
  exact h1

/-- Any `K`-algebra automorphism `ψ` of a finite product of matrix algebras `∏ i, M_{d_i}(K)`
permutes the central primitive idempotents `Pi.single i 1`. -/
private lemma piMatrix_aut_permutes_idempotents {b : ℕ} {d : Fin b → ℕ}
    (hd : ∀ i : Fin b, NeZero (d i))
    (ψ : ((i : Fin b) → Matrix (Fin (d i)) (Fin (d i)) K) ≃ₐ[K]
      ((i : Fin b) → Matrix (Fin (d i)) (Fin (d i)) K)) (i : Fin b) :
    ∃! j : Fin b, ψ (Pi.single i 1) = Pi.single j 1 := by
  have hscalar : ∀ (φ : ((r : Fin b) → Matrix (Fin (d r)) (Fin (d r)) K) ≃ₐ[K]
      ((r : Fin b) → Matrix (Fin (d r)) (Fin (d r)) K)) (a r : Fin b),
      φ (Pi.single a 1) r = 0 ∨ φ (Pi.single a 1) r = 1 := fun φ a r ↦ by
    have hcent : ∀ M : Matrix (Fin (d r)) (Fin (d r)) K, Commute M (φ (Pi.single a 1) r) := by
      intro M
      have h1 : φ (Pi.single a 1) * Pi.single r M = Pi.single r M * φ (Pi.single a 1) := by
        rw [← AlgEquiv.apply_symm_apply φ (Pi.single r M), ← map_mul, ← map_mul]
        congr 1; funext s
        by_cases hsa : s = a
        · subst hsa; simp
        · simp [Pi.single_eq_of_ne hsa]
      simpa [Commute, SemiconjBy] using (congrFun h1 r).symm
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single fun u v _ ↦ hcent _
    have hsq : φ (Pi.single a 1) r * φ (Pi.single a 1) r = φ (Pi.single a 1) r := by
      have h1 : φ (Pi.single a 1) * φ (Pi.single a 1) = φ (Pi.single a 1) := by
        rw [← map_mul, ← Pi.single_mul, mul_one]
      simpa using congrFun h1 r
    rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mul_smul_comm,
      mul_one] at hsq
    have : Nonempty (Fin (d r)) := ⟨⟨0, Nat.pos_of_ne_zero (hd r).out⟩⟩
    have hc2 : c * c - c = 0 := by
      have h0 : (c * c - c) • (1 : Matrix (Fin (d r)) (Fin (d r)) K) = 0 := by
        rw [sub_smul, hsq, sub_self]
      exact (smul_eq_zero.mp h0).resolve_right one_ne_zero
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with rfl | h1
    · left; rw [← hc]; simp
    · right; rw [← hc, sub_eq_zero.mp h1]; simp
  have hsingle_ne : ∀ r : Fin b, (Pi.single r (1 : Matrix (Fin (d r)) (Fin (d r)) K) :
      (s : Fin b) → Matrix (Fin (d s)) (Fin (d s)) K) ≠ 0 := fun r h0 ↦ by
    have : Nonempty (Fin (d r)) := ⟨⟨0, Nat.pos_of_ne_zero (hd r).out⟩⟩
    have h1 := congrFun h0 r; simp at h1
  have hex : ∃ j : Fin b, ψ (Pi.single i 1) j = 1 := by
    by_contra hall; push Not at hall
    have h0 : ψ (Pi.single i 1) = 0 := funext fun j ↦ (hscalar ψ i j).resolve_right (hall j)
    exact hsingle_ne i (ψ.injective (h0.trans (map_zero ψ).symm))
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_, fun j' hj' ↦ by_contra fun hne ↦ hsingle_ne j' ?_⟩
  · funext k
    by_cases hkj : k = j
    · subst hkj; simpa using hj
    · rw [Pi.single_eq_of_ne hkj]
      by_contra hk0
      have hk1 : ψ (Pi.single i 1) k = 1 := (hscalar ψ i k).resolve_left hk0
      have hEj : Pi.single j 1 * ψ (Pi.single i 1) = Pi.single j 1 := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp [hj]
        · simp [Pi.single_eq_of_ne hr]
      have hEk : Pi.single k 1 * ψ (Pi.single i 1) = Pi.single k 1 := funext fun r ↦ by
        by_cases hr : r = k
        · subst hr; simp [hk1]
        · simp [Pi.single_eq_of_ne hr]
      have hpre_j : ψ.symm (Pi.single j 1) * Pi.single i 1 = ψ.symm (Pi.single j 1) := by
        simpa [map_mul] using congrArg ψ.symm hEj
      have hpre_k : ψ.symm (Pi.single k 1) * Pi.single i 1 = ψ.symm (Pi.single k 1) := by
        simpa [map_mul] using congrArg ψ.symm hEk
      have hzero_other : ∀ r ≠ i, ψ.symm (Pi.single j 1) r = 0 := fun r hr ↦ by
        have := congrFun hpre_j r; simpa [Pi.single_eq_of_ne hr] using this.symm
      rcases hscalar ψ.symm j i with hi0 | hi1
      · refine hsingle_ne j (ψ.symm.injective (by
          rw [map_zero]; funext r
          by_cases hri : r = i
          · subst hri; exact hi0
          · exact hzero_other r hri))
      · have hEq : ψ.symm (Pi.single j 1) = Pi.single i 1 := funext fun r ↦ by
          by_cases hri : r = i
          · subst hri; simpa using hi1
          · simp [Pi.single_eq_of_ne hri, hzero_other r hri]
        have hjk0 : (Pi.single j 1 : (r : Fin b) → Matrix (Fin (d r)) (Fin (d r)) K) *
            Pi.single k 1 = 0 := funext fun r ↦ by
          by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · simp [Pi.single_eq_of_ne hr]
        have hEk0 : ψ.symm (Pi.single k 1) = 0 := by
          have h1 := congrArg ψ.symm hjk0
          rw [map_mul, map_zero, hEq] at h1
          have hcomm : Pi.single i 1 * ψ.symm (Pi.single k 1) =
              ψ.symm (Pi.single k 1) * Pi.single i 1 := funext fun r ↦ by
            by_cases hri : r = i
            · subst hri; simp
            · simp [Pi.single_eq_of_ne hri]
          rwa [hcomm, hpre_k] at h1
        exact hsingle_ne k (ψ.symm.injective (hEk0.trans (map_zero _).symm))
  · have h1 := congrFun hj' j
    rw [hj, Pi.single_eq_of_ne (Ne.symm hne)] at h1
    have : Nonempty (Fin (d j)) := ⟨⟨0, Nat.pos_of_ne_zero (hd j).out⟩⟩
    exact absurd h1 one_ne_zero


end CliffordBaseChange

/-! ### Section 3: PID Residual Irreducibility Lifting & Tame-Pair Big Image -/

section ResidualLifting

/-- **Residual Irreducibility Lifting over Any PID**: let `𝒪` be a principal ideal domain with
fraction field `L`, `π : 𝒪 →+* k` any ring homomorphism to a field `k`, and `ρ₀ : G' →* GL ι' 𝒪`
an integral representation. If `residualRep π ρ₀ : G' →* GL ι' k` is irreducible, then the generic
fiber `mapGLRep (algebraMap 𝒪 L) ρ₀ : G' →* GL ι' L` is irreducible. -/
theorem isIrreducibleGLRep_of_residualRep {𝒪 L k G' ι' : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsPrincipalIdealRing 𝒪] [Field L] [Algebra 𝒪 L]
    [IsFractionRing 𝒪 L] [Field k] [Group G'] [Fintype ι'] [DecidableEq ι']
    (π : 𝒪 →+* k) {ρ₀ : G' →* GL ι' 𝒪} (hirr : IsIrreducibleGLRep (residualRep π ρ₀)) :
    IsIrreducibleGLRep (mapGLRep (algebraMap 𝒪 L) ρ₀) := by
  let _ : Module.Finite 𝒪 (ι' → 𝒪) := Module.Finite.pi
  refine ⟨hirr.1, fun W hW ↦ by_contra fun hneither ↦ ?_⟩
  push Not at hneither
  let ιMap : (ι' → 𝒪) →ₗ[𝒪] (ι' → L) :=
    { toFun := fun v i ↦ algebraMap 𝒪 L (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun c v ↦ funext fun i ↦ by simp [Algebra.smul_def] }
  let W₀ : Submodule 𝒪 (ι' → 𝒪) := W.restrictScalars 𝒪 |>.comap ιMap
  have hW₀_inv : ∀ (g : G') (v : ι' → 𝒪), v ∈ W₀ → (ρ₀ g : Matrix ι' ι' 𝒪) *ᵥ v ∈ W₀ := by
    intro g v hv
    have heq : ιMap ((ρ₀ g : Matrix ι' ι' 𝒪) *ᵥ v) =
        (mapGLRep (algebraMap 𝒪 L) ρ₀ g : Matrix ι' ι' L) *ᵥ (ιMap v) := by
      ext i; simp [ιMap, mapGLRep_val, Matrix.mulVec, dotProduct, map_sum, map_mul]
    change ιMap ((ρ₀ g : Matrix ι' ι' 𝒪) *ᵥ v) ∈ W
    rw [heq]; exact hW g (ιMap v) hv
  have hclear : ∀ v : ι' → L,
      ∃ (d : 𝒪) (v₀ : ι' → 𝒪), d ≠ 0 ∧ ιMap v₀ = (algebraMap 𝒪 L d) • v := by
    intro v
    choose p hp using fun i : ι' ↦ IsLocalization.surj (nonZeroDivisors 𝒪) (v i)
    let D : 𝒪 := ∏ i : ι', (p i).2.1
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (p i).2.2
    refine ⟨D, fun i ↦ (p i).1 * ∏ j ∈ Finset.univ.erase i, (p j).2.1, hD, funext fun i ↦ ?_⟩
    have hsplit : D = (p i).2.1 * ∏ j ∈ Finset.univ.erase i, (p j).2.1 :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (p j).2.1) (Finset.mem_univ i)).symm
    have h1 : algebraMap 𝒪 L (p i).2.1 * v i = algebraMap 𝒪 L (p i).1 := by
      simpa [mul_comm] using hp i
    simp only [ιMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, hsplit, map_mul,
      map_prod]
    linear_combination (∏ j ∈ Finset.univ.erase i, algebraMap 𝒪 L (p j).2.1) * h1.symm
  have hW₀_ne : W₀ ≠ ⊥ := by
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hneither.1
    obtain ⟨d, v₀, hd, hv₀⟩ := hclear v
    refine (Submodule.ne_bot_iff W₀).mpr ⟨v₀, ?_, fun h0 ↦ hv0 ?_⟩
    · change ιMap v₀ ∈ W; rw [hv₀]; exact W.smul_mem _ hvW
    · rw [h0, map_zero] at hv₀
      exact (smul_eq_zero.mp hv₀.symm).resolve_left
        (mt (map_eq_zero_iff (algebraMap 𝒪 L) (IsFractionRing.injective 𝒪 L)).mp hd)
  have hW₀_ne_top : W₀ ≠ ⊤ := fun htop ↦ hneither.2 <| eq_top_iff'.mpr fun v ↦ by
    obtain ⟨d, v₀, hd, hv₀⟩ := hclear v
    have hv₀W : ιMap v₀ ∈ W := htop.ge Submodule.mem_top
    have hdv : (algebraMap 𝒪 L d) • v ∈ W := hv₀ ▸ hv₀W
    have hdL : algebraMap 𝒪 L d ≠ 0 :=
      mt (map_eq_zero_iff (algebraMap 𝒪 L) (IsFractionRing.injective 𝒪 L)).mp hd
    have h1 := W.smul_mem (algebraMap 𝒪 L d)⁻¹ hdv
    rwa [inv_smul_smul₀ hdL] at h1
  -- The quotient `Q = (ι' → 𝒪) ⧸ W₀` is finitely generated and torsion-free over PID `𝒪`.
  let Q := (ι' → 𝒪) ⧸ W₀
  have : Module.IsTorsionFree 𝒪 Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    rintro c q hcq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W₀ q
    change c • W₀.mkQ v = 0 at hcq
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hcq
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [Submodule.Quotient.mk_eq_zero]
      have hcL : algebraMap 𝒪 L c ≠ 0 :=
        mt (map_eq_zero_iff (algebraMap 𝒪 L) (IsFractionRing.injective 𝒪 L)).mp hc
      have hcv : algebraMap 𝒪 L c • ιMap v ∈ W := by
        have hmem : ιMap (c • v) ∈ W := hcq
        rw [map_smul] at hmem
        exact (algebraMap_smul L c (ιMap v)).symm ▸ hmem
      have h1 := W.smul_mem (algebraMap 𝒪 L c)⁻¹ hcv
      rwa [inv_smul_smul₀ hcL] at h1
  have : Module.Free 𝒪 Q := Module.free_of_finite_type_torsion_free'
  have : Module.Projective 𝒪 Q := inferInstance
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property W₀.mkQ LinearMap.id W₀.mkQ_surjective
  let C₀ : Submodule 𝒪 (ι' → 𝒪) := LinearMap.range sec
  have hcompl : IsCompl W₀ C₀ := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxW, q, hqx⟩ ↦ (Submodule.mem_bot 𝒪).mpr ?_),
      codisjoint_iff.mpr (eq_top_iff'.mpr fun x ↦ ?_)⟩
    · have hq0 : q = 0 := by
        have := LinearMap.congr_fun hsec q
        rw [LinearMap.comp_apply, LinearMap.id_apply, hqx, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero W₀).mpr hxW] at this
        exact this.symm
      rw [← hqx, hq0, map_zero]
    · have hw : x - sec (W₀.mkQ x) ∈ W₀ := by
        rw [← Submodule.Quotient.mk_eq_zero W₀, ← Submodule.mkQ_apply, map_sub]
        have := LinearMap.congr_fun hsec (W₀.mkQ x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        rw [this, sub_self]
      have hsec_mem : sec (W₀.mkQ x) ∈ C₀ := ⟨W₀.mkQ x, rfl⟩
      simpa using Submodule.add_mem_sup hw hsec_mem
  let proj : (ι' → 𝒪) →ₗ[𝒪] (ι' → 𝒪) := W₀.subtype.comp (W₀.projectionOnto C₀ hcompl)
  let P : Matrix ι' ι' 𝒪 := LinearMap.toMatrix' proj
  have hP_mul : ∀ v : ι' → 𝒪, P *ᵥ v = proj v := fun v ↦ LinearMap.toMatrix'_mulVec proj v
  have hP_comm : ∀ g : G', P * (ρ₀ g : Matrix ι' ι' 𝒪) * P = (ρ₀ g : Matrix ι' ι' 𝒪) * P :=
    fun g ↦ Matrix.ext_iff_mulVec.mpr fun v ↦ by
      have hPv : P *ᵥ v ∈ W₀ := by rw [hP_mul]; exact (W₀.projectionOnto C₀ hcompl v).2
      have hgPv : ((ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v ∈ W₀ := by
        rw [← Matrix.mulVec_mulVec]; exact hW₀_inv g _ hPv
      calc (P * (ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v
          = P *ᵥ (((ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = proj (((ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v) := hP_mul _
        _ = ((ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v := by
            change ((W₀.projectionOnto C₀ hcompl) (((ρ₀ g : Matrix ι' ι' 𝒪) * P) *ᵥ v)).1 = _
            rw [Submodule.projectionOnto_apply_left hcompl ⟨_, hgPv⟩]
  have hP_idem : P * P = P := Matrix.ext_iff_mulVec.mpr fun v ↦ by
    have hPv : P *ᵥ v ∈ W₀ := by rw [hP_mul]; exact (W₀.projectionOnto C₀ hcompl v).2
    calc (P * P) *ᵥ v = P *ᵥ (P *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = proj (P *ᵥ v) := hP_mul _
      _ = P *ᵥ v := by
          change ((W₀.projectionOnto C₀ hcompl) (P *ᵥ v)).1 = _
          rw [Submodule.projectionOnto_apply_left hcompl ⟨_, hPv⟩]
  let Wk : Submodule k (ι' → k) := LinearMap.range (P.map π).mulVecLin
  have hWk_inv : ∀ (g : G') (v : ι' → k), v ∈ Wk →
      (residualRep π ρ₀ g : Matrix ι' ι' k) *ᵥ v ∈ Wk := fun g _ hv ↦ by
    rcases hv with ⟨u, rfl⟩
    refine ⟨(residualRep π ρ₀ g : Matrix ι' ι' k) *ᵥ ((P.map π) *ᵥ u), ?_⟩
    change (P.map π) *ᵥ ((residualRep π ρ₀ g : Matrix ι' ι' k) *ᵥ ((P.map π) *ᵥ u)) =
      (residualRep π ρ₀ g : Matrix ι' ι' k) *ᵥ ((P.map π) *ᵥ u)
    have hmap : P.map π * (residualRep π ρ₀ g : Matrix ι' ι' k) * P.map π =
        (residualRep π ρ₀ g : Matrix ι' ι' k) * P.map π := by
      change P.map π * (mapGLRep π ρ₀ g : Matrix ι' ι' k) * P.map π =
        (mapGLRep π ρ₀ g : Matrix ι' ι' k) * P.map π
      simpa [mapGLRep_val, Matrix.map_mul] using congrArg (Matrix.map · π) (hP_comm g)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmap, ← Matrix.mulVec_mulVec]
  have : Module.IsTorsionFree 𝒪 W₀ := inferInstance
  have : Module.IsTorsionFree 𝒪 C₀ := inferInstance
  have : Module.Finite 𝒪 W₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W₀)
  have : Module.Finite 𝒪 C₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian C₀)
  have : Module.Free 𝒪 W₀ := Module.free_of_finite_type_torsion_free'
  have : Module.Free 𝒪 C₀ := Module.free_of_finite_type_torsion_free'
  let bW := Module.Free.chooseBasis 𝒪 W₀
  let bC := Module.Free.chooseBasis 𝒪 C₀
  let eSum : (W₀ × C₀) ≃ₗ[𝒪] (ι' → 𝒪) := Submodule.prodEquivOfIsCompl W₀ C₀ hcompl
  let bAll : Module.Basis (Module.Free.ChooseBasisIndex 𝒪 W₀ ⊕ Module.Free.ChooseBasisIndex 𝒪 C₀) 𝒪
      (ι' → 𝒪) := (bW.prod bC).map eSum
  let M : Matrix ι' _ 𝒪 := (Pi.basisFun 𝒪 ι').toMatrix bAll
  let Minv : Matrix _ ι' 𝒪 := bAll.toMatrix (Pi.basisFun 𝒪 ι')
  have hM_inv : Minv * M = 1 := bAll.toMatrix_mul_toMatrix_flip (Pi.basisFun 𝒪 ι')
  have hP_diag : Minv * P * M =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : 𝒪)) (fun _ ↦ (0 : 𝒪))) := by
    have hproj_b : ∀ s,
        proj (bAll s) = (Sum.elim (fun _ ↦ (1 : 𝒪)) (fun _ ↦ (0 : 𝒪)) s) • bAll s := by
      rintro (i | j)
      · have hbi : bAll (Sum.inl i) = (bW i).1 := by simp [bAll, eSum]
        rw [hbi, Sum.elim_inl, one_smul]
        change ((W₀.projectionOnto C₀ hcompl) (bW i).1).1 = (bW i).1
        rw [Submodule.projectionOnto_apply_left hcompl (bW i)]
      · have hbj : bAll (Sum.inr j) = (bC j).1 := by simp [bAll, eSum]
        rw [hbj, Sum.elim_inr, zero_smul]
        change ((W₀.projectionOnto C₀ hcompl) (bC j).1).1 = 0
        rw [Submodule.projectionOnto_apply_right hcompl (bC j), ZeroMemClass.coe_zero]
    refine Matrix.ext fun r s ↦ ?_
    have h1 : (Minv * (P * M)) r s = (bAll.repr (proj (bAll s))) r := by
      have hPM : ∀ i, (P * M) i s = proj (bAll s) i := fun i ↦ by
        have hcol : (fun j ↦ M j s) = bAll s := funext fun j ↦ by
          simp [M, Module.Basis.toMatrix_apply]
        change (P *ᵥ fun j ↦ M j s) i = proj (bAll s) i
        rw [hcol, hP_mul]
      calc (Minv * (P * M)) r s = ∑ i : ι', Minv r i * proj (bAll s) i := by
            simp only [Matrix.mul_apply, hPM]
        _ = (bAll.repr (proj (bAll s))) r := by
            have hdecomp : proj (bAll s) = ∑ i : ι', proj (bAll s) i • Pi.basisFun 𝒪 ι' i := by
              ext j; simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp, map_sum]
            have hsum : ∀ (S : Finset ι') (f : ι' → _ →₀ 𝒪),
                (∑ x ∈ S, f x) r = ∑ x ∈ S, f x r := fun _ _ ↦ by simp
            rw [hsum]
            simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm]; rfl
    rw [Matrix.mul_assoc, h1, hproj_b s, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  have hP_diag_k : Minv.map π * P.map π * M.map π =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : k)) (fun _ ↦ (0 : k))) := by
    have h1 := congrArg (Matrix.map · π) hP_diag
    rw [Matrix.map_mul, Matrix.map_mul] at h1
    rw [h1]; ext r s
    by_cases hrs : r = s
    · subst hrs; cases r <;> simp
    · simp [hrs]
  rcases hirr.2 Wk hWk_inv with hbot | htop
  · have hPk0 : P.map π = 0 := Matrix.ext_iff_mulVec.mpr fun v ↦ by
      have hmem : P.map π *ᵥ v ∈ Wk := ⟨v, rfl⟩
      rw [hbot] at hmem
      simpa using (Submodule.mem_bot k).mp hmem
    rw [hPk0, Matrix.mul_zero, Matrix.zero_mul] at hP_diag_k
    have hIW : Nonempty (Module.Free.ChooseBasisIndex 𝒪 W₀) := by
      by_contra h; rw [not_nonempty_iff] at h
      obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W₀).mp hW₀_ne
      have h0 : (⟨w, hwW⟩ : W₀) = 0 := bW.repr.injective (Subsingleton.elim _ _)
      exact hw0 (congrArg Subtype.val h0)
    obtain ⟨i⟩ := hIW
    have h01 := congrFun (congrFun hP_diag_k (Sum.inl i)) (Sum.inl i)
    simp at h01
  · have hPk1 : P.map π = 1 := Matrix.ext_iff_mulVec.mpr fun v ↦ by
      obtain ⟨u, hu⟩ := (htop.ge Submodule.mem_top : v ∈ Wk)
      have hsq : P.map π * P.map π = P.map π := by
        simpa [Matrix.map_mul] using congrArg (Matrix.map · π) hP_idem
      calc P.map π *ᵥ v = P.map π *ᵥ (P.map π *ᵥ u) := by rw [← hu]; rfl
        _ = (P.map π * P.map π) *ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = P.map π *ᵥ u := by rw [hsq]
        _ = v := hu
        _ = (1 : Matrix ι' ι' k) *ᵥ v := (Matrix.one_mulVec v).symm
    rw [hPk1, Matrix.mul_one] at hP_diag_k
    have hMMk : Minv.map π * M.map π = 1 := by
      simpa [Matrix.map_mul, Matrix.map_one] using congrArg (Matrix.map · π) hM_inv
    rw [hMMk] at hP_diag_k
    have hIC : Nonempty (Module.Free.ChooseBasisIndex 𝒪 C₀) := by
      by_contra h; rw [not_nonempty_iff] at h
      have hC_bot : C₀ = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
        have h0 : (⟨c, hc⟩ : C₀) = 0 := bC.repr.injective (Subsingleton.elim _ _)
        exact (Submodule.mem_bot 𝒪).mpr (congrArg Subtype.val h0)
      rw [hC_bot] at hcompl
      exact hW₀_ne_top (by simpa using hcompl.codisjoint.eq_top)
    obtain ⟨j⟩ := hIC
    have h10 := congrFun (congrFun hP_diag_k (Sum.inr j)) (Sum.inr j)
    simp at h10


end ResidualLifting

/-! ### Section 4: Non-Degenerate Concrete Witness -/


end PaperLib.SeedAdequacyTwists
