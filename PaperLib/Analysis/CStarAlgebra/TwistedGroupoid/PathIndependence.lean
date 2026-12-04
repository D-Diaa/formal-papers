/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.TorusBundleContinuity

/-!
# Path-Independence of ELPW Parallel Transport

Proves that ELPW parallel transport $K_0(A_{\theta_0(0)}) \xrightarrow{\sim} K_0(A_{\theta_0(1)})$
for twisted torus bundles over $[0, 1]$ depends only on the endpoints $\theta_0(0) = \theta_1(0)$
and $\theta_0(1) = \theta_1(1)$, via a linear homotopy on the unit square $[0, 1]^2$ and
contractible-base ELPW rigidity.

## Main declarations

- `CStarAlgebra.elpwParallelTransport_eq_of_endpoints`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section PathIndependence

/-- Composition functoriality of `StarProjection.OrderedK0.map` for unital `ℂ`-`$*$`-algebra
homomorphisms. -/
private lemma orderedK0_map_comp_starAlgHom {A B C : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) (x : StarProjection.OrderedK0 A) :
    StarProjection.OrderedK0.map (ψ.comp φ) x =
      StarProjection.OrderedK0.map ψ (StarProjection.OrderedK0.map φ x) := by
  let ψ' : B →⋆ₙ+* C := NonUnitalStarRingHom.ofClass ψ
  let φ' : A →⋆ₙ+* B := NonUnitalStarRingHom.ofClass φ
  have h1 : StarProjection.OrderedK0.map (ψ.comp φ) =
      StarProjection.OrderedK0.map (ψ'.comp φ') :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  have h2 : StarProjection.OrderedK0.map (ψ'.comp φ') =
      (StarProjection.OrderedK0.map ψ').comp (StarProjection.OrderedK0.map φ') :=
    StarProjection.OrderedK0.map_comp ψ' φ'
  have h3 : StarProjection.OrderedK0.map ψ' = StarProjection.OrderedK0.map ψ :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  have h4 : StarProjection.OrderedK0.map φ' = StarProjection.OrderedK0.map φ :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  rw [h1, h2, h3, h4, AddMonoidHom.comp_apply]

/-- Transporting `twistedLeftRegular` along an equality of skew matrices via `eqRec` of
`StarAlgEquiv.refl`. -/
private lemma eqRec_torus_starAlgEquiv_gen {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : M₁ = M₂) (j : Fin n) :
    (h ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂))
      (twistedLeftRegular (torusCocycle M₁) (torusLatticeGen j) : _) =
      (twistedLeftRegular (torusCocycle M₂) (torusLatticeGen j) : _) := by
  cases h; rfl

/-- Transporting `twistedLeftRegular` along the inverse of an `eqRec` of `StarAlgEquiv.refl`. -/
private lemma eqRec_torus_starAlgEquiv_symm_gen {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : M₁ = M₂) (j : Fin n) :
    ((h.symm ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁)).symm)
      (twistedLeftRegular (torusCocycle M₁) (torusLatticeGen j) : _) =
      (twistedLeftRegular (torusCocycle M₂) (torusLatticeGen j) : _) := by
  cases h; rfl

/-- Coherence of `eqRec` inverse `StarAlgEquiv.refl`. -/
private lemma eqRec_torus_starAlgEquiv_symm_eq {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ h₂ : M₁ = M₂) :
    ((h₁.symm ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁)).symm) =
      (h₂ ▸ StarAlgEquiv.refl ℂ _ :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂)) := by
  cases h₁; rfl

/-- Coherence of `eqRec` transitive composition of `StarAlgEquiv.refl`. -/
private lemma eqRec_torus_starAlgEquiv_trans {n : ℕ} {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℝ}
    (h₁₃ : M₁ = M₃) (h₁₂ : M₁ = M₂) (h₂₃ : M₂ = M₃) :
    (h₁₃ ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₃)) =
    ((h₁₂.symm ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₁)).symm).trans
      (h₂₃ ▸ StarAlgEquiv.refl ℂ _ :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₂) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle M₃)) := by
  cases h₁₂; cases h₂₃; rfl

/-- **Path-independence of ELPW parallel transport**: for any two continuous alternating paths
$\theta_0, \theta_1 : [0, 1] \to \mathrm{Alt}_n(\mathbb{R})$ with matching endpoints
$\theta_0(0) = \theta_1(0)$ and $\theta_0(1) = \theta_1(1)$, the ELPW parallel transport
isomorphisms $K_0(A_{\theta_0(0)}) \xrightarrow{\sim} K_0(A_{\theta_0(1)})$ and
$K_0(A_{\theta_1(0)}) \xrightarrow{\sim} K_0(A_{\theta_1(1)})$ coincide under the canonical
endpoint identifications. -/
theorem elpwParallelTransport_eq_of_endpoints {n : ℕ}
    {θ₀ θ₁ : unitInterval → Matrix (Fin n) (Fin n) ℝ}
    (hθ₀ : Continuous θ₀) (halt₀ : ∀ t, (θ₀ t).IsAlternating)
    (hθ₁ : Continuous θ₁) (halt₁ : ∀ t, (θ₁ t).IsAlternating)
    (h0 : θ₀ 0 = θ₁ 0) (h1 : θ₀ 1 = θ₁ 1)
    (g : StarProjection.OrderedK0
      (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)))) :
    let e0 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 0)) :=
      h0 ▸ StarAlgEquiv.refl ℂ _
    let e1 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 1)) :=
      h1 ▸ StarAlgEquiv.refl ℂ _
    StarProjection.OrderedK0.congrStarAlgEquiv e1
        (elpwParallelTransport (twistedTorusBundle_isNoncommutativeTorusBundle hθ₀ halt₀) 0 1 g) =
      elpwParallelTransport (twistedTorusBundle_isNoncommutativeTorusBundle hθ₁ halt₁) 0 1
        (StarProjection.OrderedK0.congrStarAlgEquiv e0 g) := by
  dsimp only
  let e0 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 0)) :=
    h0 ▸ StarAlgEquiv.refl ℂ _
  let e1 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 1)) :=
    h1 ▸ StarAlgEquiv.refl ℂ _
  let Θ : unitInterval × unitInterval → Matrix (Fin n) (Fin n) ℝ := fun p ↦
    (1 - (p.1 : ℝ)) • θ₀ p.2 + (p.1 : ℝ) • θ₁ p.2
  have hΘ : Continuous Θ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hθ₀.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul (hθ₁.comp continuous_snd))
  have haltΘ : ∀ p, (Θ p).IsAlternating := fun p ↦ by
    rw [Matrix.isAlternating_iff]
    refine ⟨by
        ext i j
        simp only [Θ, Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, (halt₀ p.2).apply_symm j i, (halt₁ p.2).apply_symm j i]
        ring,
      fun i ↦ by
        simp only [Θ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          (halt₀ p.2).diag_eq_zero i, (halt₁ p.2).diag_eq_zero i, mul_zero, add_zero]⟩
  have hΘ_s0 : ∀ t, Θ (0, t) = θ₀ t := fun t ↦ by simp [Θ]
  have hΘ_s1 : ∀ t, Θ (1, t) = θ₁ t := fun t ↦ by simp [Θ]
  have hΘ_t0 : ∀ s, Θ (s, 0) = θ₀ 0 := fun s ↦ by
    ext i j; simp only [Θ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← h0]; ring
  have hΘ_t1 : ∀ s, Θ (s, 1) = θ₀ 1 := fun s ↦ by
    ext i j; simp only [Θ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← h1]; ring
  let mkRestr (s : unitInterval) {θ' : unitInterval → Matrix (Fin n) (Fin n) ℝ}
      (hθ' : Continuous θ') (halt' : ∀ t, (θ' t).IsAlternating)
      (hs : ∀ t, Θ (s, t) = θ' t) :
      {r : TwistedTorusBundle hΘ haltΘ →⋆ₐ[ℂ] TwistedTorusBundle hθ' halt' //
        ∀ t, (TwistedTorusBundle.eval hθ' halt' t).comp r =
          (hs t ▸ StarAlgEquiv.refl ℂ _ :
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (s, t))) ≃⋆ₐ[ℂ]
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ' t))).toStarAlgHom.comp
            (TwistedTorusBundle.eval hΘ haltΘ (s, t))} := by
    let pullC : C(unitInterval × unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
      { toFun := fun f ↦ ⟨fun t ↦ f (s, t),
          f.continuous.comp (continuous_const.prodMk continuous_id)⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
    let ι' := (TwistedTorusBundle.centerIncl hθ' halt').comp pullC
    have hcent' : ∀ f b, ι' f * b = b * ι' f := fun f b ↦
      TwistedTorusBundle.centerIncl_comm hθ' halt' (pullC f) b
    have hrel' : ∀ j l, (TwistedTorusBundle.gen hθ' halt' j : _) *
        (TwistedTorusBundle.gen hθ' halt' l : _) =
        ι' (twistedBundlePhase hΘ j l) *
          ((TwistedTorusBundle.gen hθ' halt' l : _) * (TwistedTorusBundle.gen hθ' halt' j : _)) :=
      fun j l ↦ by
        have hp : pullC (twistedBundlePhase hΘ j l) = twistedBundlePhase hθ' j l :=
          ContinuousMap.ext fun t ↦ by
            change Complex.exp (2 * Real.pi * Complex.I * Θ (s, t) j l) =
              Complex.exp (2 * Real.pi * Complex.I * θ' t j l)
            rw [hs t]
        change _ = TwistedTorusBundle.centerIncl hθ' halt' (pullC (twistedBundlePhase hΘ j l)) * _
        rw [hp]; exact TwistedTorusBundle.gen_twist hθ' halt' j l
    have hex := TwistedTorusBundle.existsUnique_lift hΘ haltΘ ι'
      (TwistedTorusBundle.gen hθ' halt') hcent' hrel'
    refine ⟨Classical.choose hex, fun t ↦ ?_⟩
    have hr := (Classical.choose_spec hex).1
    let eqv : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (s, t))) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ' t)) :=
      hs t ▸ StarAlgEquiv.refl ℂ _
    let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ' t))
    let ιA : C(unitInterval × unitInterval, ℂ) →⋆ₐ[ℂ] A :=
      { toFun := fun f ↦ f (s, t) • (1 : A), map_one' := one_smul ℂ _,
        map_mul' := fun f g ↦ by
          change (f (s, t) * g (s, t)) • (1 : A) = (f (s, t) • (1 : A)) * (g (s, t) • (1 : A))
          rw [smul_mul_smul_comm, mul_one],
        map_zero' := zero_smul ℂ _,
        map_add' := fun f g ↦ add_smul (f (s, t)) (g (s, t)) (1 : A),
        commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
        map_star' := fun f ↦ by
          change star (f (s, t)) • (1 : A) = star (f (s, t) • (1 : A))
          rw [star_smul, star_one] }
    have hcentA : ∀ f (a : A), ιA f * a = a * ιA f := fun f a ↦ by
      change (f (s, t) • (1 : A)) * a = a * (f (s, t) • (1 : A))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    let uA := fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ' t)) (torusLatticeGen j)
    have hrelA : ∀ j l, (uA j : A) * (uA l : A) =
        ιA (twistedBundlePhase hΘ j l) * ((uA l : A) * (uA j : A)) := fun j l ↦ by
      rw [twistedLeftRegular_torus_isTwistedUnitaryFamily (halt' t) j l]
      change _ = (Complex.exp (2 * Real.pi * Complex.I * Θ (s, t) j l) • (1 : A)) * _
      rw [hs t, smul_mul_assoc, one_mul]
    obtain ⟨_, _, hu⟩ := TwistedTorusBundle.existsUnique_lift hΘ haltΘ ιA uA hcentA hrelA
    refine (hu ((TwistedTorusBundle.eval hθ' halt' t).comp (Classical.choose hex))
      ⟨fun f ↦ by
          change TwistedTorusBundle.eval hθ' halt' t (Classical.choose hex
            (TwistedTorusBundle.centerIncl hΘ haltΘ f)) = _
          rw [hr.1 f]; exact TwistedTorusBundle.eval_centerIncl hθ' halt' t (pullC f),
        fun j ↦ by
          change TwistedTorusBundle.eval hθ' halt' t (Classical.choose hex
            (TwistedTorusBundle.gen hΘ haltΘ j : _)) = _
          rw [hr.2 j]; exact TwistedTorusBundle.eval_gen hθ' halt' t j⟩).trans
      (hu (eqv.toStarAlgHom.comp (TwistedTorusBundle.eval hΘ haltΘ (s, t)))
      ⟨fun f ↦ by
          change eqv (TwistedTorusBundle.eval hΘ haltΘ (s, t)
            (TwistedTorusBundle.centerIncl hΘ haltΘ f)) = _
          rw [TwistedTorusBundle.eval_centerIncl, map_smul, map_one]; rfl,
        fun j ↦ by
          change eqv (TwistedTorusBundle.eval hΘ haltΘ (s, t)
            (TwistedTorusBundle.gen hΘ haltΘ j : _)) = _
          rw [TwistedTorusBundle.eval_gen]
          exact eqRec_torus_starAlgEquiv_gen (hs t) j⟩).symm
  have hedge : ∀ (t : unitInterval) (ht : ∀ s, Θ (s, t) = θ₀ t)
      (x : StarProjection.OrderedK0 (TwistedTorusBundle hΘ haltΘ)),
      StarProjection.OrderedK0.congrStarAlgEquiv
        ((ht 0).symm ▸ StarAlgEquiv.refl ℂ _ :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ t)) ≃⋆ₐ[ℂ]
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, t)))).symm
        (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (0, t)) x) =
      StarProjection.OrderedK0.congrStarAlgEquiv
        ((ht 1).symm ▸ StarAlgEquiv.refl ℂ _ :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ t)) ≃⋆ₐ[ℂ]
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, t)))).symm
        (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, t)) x) := by
    intro t ht x
    let θc : unitInterval → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ θ₀ t
    have hθc : Continuous θc := continuous_const
    have haltc : ∀ s, (θc s).IsAlternating := fun _ ↦ halt₀ t
    let pullt : C(unitInterval × unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
      { toFun := fun f ↦ ⟨fun s ↦ f (s, t),
          f.continuous.comp (continuous_id.prodMk continuous_const)⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have hex_t := TwistedTorusBundle.existsUnique_lift hΘ haltΘ
      ((TwistedTorusBundle.centerIncl hθc haltc).comp pullt)
      (TwistedTorusBundle.gen hθc haltc)
      (fun f b ↦ TwistedTorusBundle.centerIncl_comm hθc haltc (pullt f) b)
      (fun j l ↦ by
        have hp : pullt (twistedBundlePhase hΘ j l) = twistedBundlePhase hθc j l :=
          ContinuousMap.ext fun s ↦ by
            change Complex.exp (2 * Real.pi * Complex.I * Θ (s, t) j l) =
              Complex.exp (2 * Real.pi * Complex.I * θ₀ t j l)
            rw [ht s]
        change _ = TwistedTorusBundle.centerIncl hθc haltc (pullt (twistedBundlePhase hΘ j l)) * _
        rw [hp]; exact TwistedTorusBundle.gen_twist hθc haltc j l)
    let rt := Classical.choose hex_t
    have hrt := (Classical.choose_spec hex_t).1
    have hcomm_s : ∀ s : unitInterval,
        (TwistedTorusBundle.eval hθc haltc s).comp rt =
          (((ht s).symm ▸ StarAlgEquiv.refl ℂ _ :
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ t)) ≃⋆ₐ[ℂ]
            TwistedGroupCStar (Multiplicative (Fin n → ℤ))
              (torusCocycle (Θ (s, t)))).symm).toStarAlgHom.comp
            (TwistedTorusBundle.eval hΘ haltΘ (s, t)) := fun s ↦ by
      let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ t))
      let eqv_s : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (s, t))) ≃⋆ₐ[ℂ]
          A :=
        ((ht s).symm ▸ StarAlgEquiv.refl ℂ _ :
          A ≃⋆ₐ[ℂ] TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (s, t)))).symm
      let ιA : C(unitInterval × unitInterval, ℂ) →⋆ₐ[ℂ] A :=
        { toFun := fun f ↦ f (s, t) • (1 : A), map_one' := one_smul ℂ _,
          map_mul' := fun f g ↦ by
            change (f (s, t) * g (s, t)) • (1 : A) = (f (s, t) • (1 : A)) * (g (s, t) • (1 : A))
            rw [smul_mul_smul_comm, mul_one],
          map_zero' := zero_smul ℂ _,
          map_add' := fun f g ↦ add_smul (f (s, t)) (g (s, t)) (1 : A),
          commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
          map_star' := fun f ↦ by
            change star (f (s, t)) • (1 : A) = star (f (s, t) • (1 : A))
            rw [star_smul, star_one] }
      let uA := fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ₀ t)) (torusLatticeGen j)
      obtain ⟨_, _, hu⟩ := TwistedTorusBundle.existsUnique_lift hΘ haltΘ ιA uA
        (fun f a ↦ by change (f (s, t) • (1 : A)) * a = a * (f (s, t) • (1 : A))
                      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
        (fun j l ↦ by
          rw [twistedLeftRegular_torus_isTwistedUnitaryFamily (halt₀ t) j l]
          change _ = (Complex.exp (2 * Real.pi * Complex.I * Θ (s, t) j l) • (1 : A)) * _
          rw [ht s, smul_mul_assoc, one_mul])
      refine (hu ((TwistedTorusBundle.eval hθc haltc s).comp rt)
        ⟨fun f ↦ by
            change TwistedTorusBundle.eval hθc haltc s
              (rt (TwistedTorusBundle.centerIncl hΘ haltΘ f)) = _
            rw [hrt.1 f]; exact TwistedTorusBundle.eval_centerIncl hθc haltc s (pullt f),
          fun j ↦ by
            change TwistedTorusBundle.eval hθc haltc s
              (rt (TwistedTorusBundle.gen hΘ haltΘ j : _)) = _
            rw [hrt.2 j]; exact TwistedTorusBundle.eval_gen hθc haltc s j⟩).trans
        (hu (eqv_s.toStarAlgHom.comp (TwistedTorusBundle.eval hΘ haltΘ (s, t)))
        ⟨fun f ↦ by
            change eqv_s (TwistedTorusBundle.eval hΘ haltΘ (s, t)
              (TwistedTorusBundle.centerIncl hΘ haltΘ f)) = _
            rw [TwistedTorusBundle.eval_centerIncl, map_smul, map_one]; rfl,
          fun j ↦ by
            change eqv_s (TwistedTorusBundle.eval hΘ haltΘ (s, t)
              (TwistedTorusBundle.gen hΘ haltΘ j : _)) = _
            rw [TwistedTorusBundle.eval_gen]
            exact eqRec_torus_starAlgEquiv_symm_gen (ht s) j⟩).symm
    have hconst_eq : StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθc haltc 0) =
        StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθc haltc 1) := by
      let H : unitInterval → (TwistedTorusBundle hθc haltc →⋆ₙₐ[ℂ]
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ t))) :=
        fun s ↦ (TwistedTorusBundle.eval hθc haltc s).toNonUnitalStarAlgHom
      have hHcont : ∀ b : TwistedTorusBundle hθc haltc,
          Continuous fun s : unitInterval ↦ H s b := by
        let S := Submodule.span ℂ {b : TwistedTorusBundle hθc haltc |
          ∃ (f : C(unitInterval, ℂ)) (k : Fin n → ℤ),
            b = TwistedTorusBundle.centerIncl hθc haltc f *
              (TwistedTorusBundle.weyl hθc haltc k : _)}
        have hScont : ∀ w ∈ S, Continuous fun s : unitInterval ↦ H s w := by
          intro w hw
          refine Submodule.span_induction (fun u hu ↦ ?_)
            (by simp only [map_zero]; exact continuous_const)
            (fun u v _ _ hu hv ↦ by simp only [map_add]; exact hu.add hv)
            (fun c u _ hu ↦ by simp only [map_smul]; exact hu.const_smul c) hw
          rcases hu with ⟨f, k, rfl⟩
          have hfn : (fun s : unitInterval ↦ H s (TwistedTorusBundle.centerIncl hθc haltc f *
              (TwistedTorusBundle.weyl hθc haltc k : _))) =
              fun s : unitInterval ↦ f s • (TwistedTorusBundle.eval hθc haltc 0
                (TwistedTorusBundle.weyl hθc haltc k : _)) := funext fun s ↦ by
            change TwistedTorusBundle.eval hθc haltc s (TwistedTorusBundle.centerIncl hθc haltc f *
              (TwistedTorusBundle.weyl hθc haltc k : _)) = _
            rw [map_mul, TwistedTorusBundle.eval_centerIncl, smul_mul_assoc, one_mul,
              TwistedTorusBundle.eval_weyl, TwistedTorusBundle.eval_weyl]
          rw [hfn]; exact f.continuous.smul continuous_const
        intro b
        rw [Metric.continuous_iff]
        intro s₀ ε hε
        obtain ⟨w, hwS, hwb⟩ := Metric.mem_closure_iff.mp
          (TwistedTorusBundle.span_center_weyl_dense hθc haltc b) (ε / 3) (by positivity)
        rw [dist_eq_norm] at hwb
        obtain ⟨δ, hδ, hδw⟩ := Metric.continuous_iff.mp (hScont w hwS) s₀ (ε / 3) (by positivity)
        refine ⟨δ, hδ, fun s hs ↦ ?_⟩
        have h1 : dist (H s b) (H s w) ≤ ε / 3 := by
          rw [dist_eq_norm, ← map_sub]
          exact (NonUnitalStarAlgHom.norm_apply_le (H s) (b - w)).trans hwb.le
        have h2 : dist (H s w) (H s₀ w) < ε / 3 := hδw s hs
        have h3 : dist (H s₀ w) (H s₀ b) ≤ ε / 3 := by
          rw [dist_comm, dist_eq_norm, ← map_sub]
          exact (NonUnitalStarAlgHom.norm_apply_le (H s₀) (b - w)).trans hwb.le
        calc dist (H s b) (H s₀ b)
            ≤ dist (H s b) (H s w) + dist (H s w) (H s₀ b) := dist_triangle _ _ _
          _ ≤ dist (H s b) (H s w) + (dist (H s w) (H s₀ w) + dist (H s₀ w) (H s₀ b)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ < ε := by linarith
      have hnu := NonUnitalK0.map_eq_of_homotopy hHcont
      ext y
      have hy := DFunLike.congr_fun hnu (NonUnitalK0.unitalEquiv _ y)
      rw [NonUnitalK0.unitalEquiv_natural, NonUnitalK0.unitalEquiv_natural] at hy
      exact (NonUnitalK0.unitalEquiv _).injective hy
    have h0' := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ x) (hcomm_s 0)
    have h1' := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ x) (hcomm_s 1)
    rw [orderedK0_map_comp_starAlgHom, orderedK0_map_comp_starAlgHom] at h0' h1'
    have hmid : StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθc haltc 0)
        (StarProjection.OrderedK0.map rt x) =
        StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθc haltc 1)
          (StarProjection.OrderedK0.map rt x) := DFunLike.congr_fun hconst_eq _
    exact h0'.symm.trans (hmid.trans h1')
  rcases mkRestr 0 hθ₀ halt₀ hΘ_s0 with ⟨r0, hr0⟩
  rcases mkRestr 1 hθ₁ halt₁ hΘ_s1 with ⟨r1, hr1⟩
  let eqv00 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, 0))) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) :=
    hΘ_s0 0 ▸ StarAlgEquiv.refl ℂ _
  obtain ⟨X₀, hX₀⟩ := (elpw_twistedTorusBundle_square_k0_bijective hΘ haltΘ (0, 0)).2
    ((StarProjection.OrderedK0.congrStarAlgEquiv eqv00).symm g)
  have hX0_eval0 : StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθ₀ halt₀ 0)
      (StarProjection.OrderedK0.map r0 X₀) = g := by
    have hc := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ X₀) (hr0 0)
    rw [orderedK0_map_comp_starAlgHom, orderedK0_map_comp_starAlgHom] at hc
    rw [hc, hX₀]
    exact AddEquiv.apply_symm_apply (StarProjection.OrderedK0.congrStarAlgEquiv eqv00) g
  have hX0_eval1 : StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθ₁ halt₁ 0)
      (StarProjection.OrderedK0.map r1 X₀) = StarProjection.OrderedK0.congrStarAlgEquiv e0 g := by
    have hc := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ X₀) (hr1 0)
    rw [orderedK0_map_comp_starAlgHom, orderedK0_map_comp_starAlgHom] at hc
    rw [hc]
    have hed0 := hedge 0 hΘ_t0 X₀
    have hL : StarProjection.OrderedK0.congrStarAlgEquiv
          ((hΘ_t0 0).symm ▸ StarAlgEquiv.refl ℂ _ :
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) ≃⋆ₐ[ℂ]
            TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, 0)))).symm
          (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (0, 0)) X₀) = g := by
      rw [hX₀, eqRec_torus_starAlgEquiv_symm_eq (hΘ_t0 0) (hΘ_s0 0)]
      exact AddEquiv.apply_symm_apply (StarProjection.OrderedK0.congrStarAlgEquiv eqv00) g
    rw [hL] at hed0
    have hsame1 : (hΘ_s1 0 ▸ StarAlgEquiv.refl ℂ _ :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 0))) ≃⋆ₐ[ℂ]
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 0))) =
        ((hΘ_t0 1).symm ▸ StarAlgEquiv.refl ℂ _ :
          TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) ≃⋆ₐ[ℂ]
          TwistedGroupCStar (Multiplicative (Fin n → ℤ))
            (torusCocycle (Θ (1, 0)))).symm.trans e0 :=
      eqRec_torus_starAlgEquiv_trans (hΘ_s1 0) (hΘ_t0 1) h0
    let e_10 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 0))) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 0)) :=
      hΘ_s1 0 ▸ StarAlgEquiv.refl ℂ _
    let e_10' : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 0))) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) :=
      ((hΘ_t0 1).symm ▸ StarAlgEquiv.refl ℂ _ :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 0)) ≃⋆ₐ[ℂ]
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 0)))).symm
    have hmap1 : StarProjection.OrderedK0.map e_10.toStarAlgHom
        (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, 0)) X₀) =
        StarProjection.OrderedK0.congrStarAlgEquiv e0
          (StarProjection.OrderedK0.congrStarAlgEquiv e_10'
            (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, 0)) X₀)) := by
      have hcomp_hom : e_10.toStarAlgHom = e0.toStarAlgHom.comp e_10'.toStarAlgHom := by
        ext a; exact DFunLike.congr_fun hsame1 a
      rw [hcomp_hom, orderedK0_map_comp_starAlgHom]
      rfl
    exact hmap1.trans (congrArg (StarProjection.OrderedK0.congrStarAlgEquiv e0) hed0.symm)
  change StarProjection.OrderedK0.congrStarAlgEquiv e1
      (elpwParallelTransport (twistedTorusBundle_isNoncommutativeTorusBundle hθ₀ halt₀) 0 1 g) =
    elpwParallelTransport (twistedTorusBundle_isNoncommutativeTorusBundle hθ₁ halt₁) 0 1
      (StarProjection.OrderedK0.congrStarAlgEquiv e0 g)
  rw [← hX0_eval1, elpwParallelTransport_apply_ev, ← hX0_eval0, elpwParallelTransport_apply_ev]
  have hc0 := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ X₀) (hr0 1)
  have hc1 := congrArg (fun φ ↦ StarProjection.OrderedK0.map φ X₀) (hr1 1)
  rw [orderedK0_map_comp_starAlgHom, orderedK0_map_comp_starAlgHom] at hc0 hc1
  rw [hc0, hc1]
  have hed1 := hedge 1 hΘ_t1 X₀
  let e_01 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, 1))) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) :=
    hΘ_s0 1 ▸ StarAlgEquiv.refl ℂ _
  let e_01' : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, 1))) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) :=
    ((hΘ_t1 0).symm ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (0, 1)))).symm
  let e_11 : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 1))) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₁ 1)) :=
    hΘ_s1 1 ▸ StarAlgEquiv.refl ℂ _
  let e_11' : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 1))) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) :=
    ((hΘ_t1 1).symm ▸ StarAlgEquiv.refl ℂ _ :
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ₀ 1)) ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (Θ (1, 1)))).symm
  have hsame01 : e_01 = e_01' := (eqRec_torus_starAlgEquiv_symm_eq (hΘ_t1 0) (hΘ_s0 1)).symm
  have hsame11 : e_11 = e_11'.trans e1 := eqRec_torus_starAlgEquiv_trans (hΘ_s1 1) (hΘ_t1 1) h1
  have hL1 : StarProjection.OrderedK0.map e_01.toStarAlgHom
      (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (0, 1)) X₀) =
      StarProjection.OrderedK0.congrStarAlgEquiv e_01'
        (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (0, 1)) X₀) := by
    rw [hsame01]; rfl
  have hR1 : StarProjection.OrderedK0.map e_11.toStarAlgHom
      (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, 1)) X₀) =
      StarProjection.OrderedK0.congrStarAlgEquiv e1
        (StarProjection.OrderedK0.congrStarAlgEquiv e_11'
          (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, 1)) X₀)) := by
    have hcomp_hom : e_11.toStarAlgHom = e1.toStarAlgHom.comp e_11'.toStarAlgHom := by
      ext a; exact DFunLike.congr_fun hsame11 a
    rw [hcomp_hom, orderedK0_map_comp_starAlgHom]
    rfl
  change StarProjection.OrderedK0.congrStarAlgEquiv e1
      (StarProjection.OrderedK0.map e_01.toStarAlgHom
        (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (0, 1)) X₀)) =
    StarProjection.OrderedK0.map e_11.toStarAlgHom
      (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ haltΘ (1, 1)) X₀)
  rw [hL1, hR1]
  exact congrArg (StarProjection.OrderedK0.congrStarAlgEquiv e1) hed1

end PathIndependence

end CStarAlgebra
