module

public import PaperLib.LinearAlgebra.ExteriorPower.RightExact
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.RingTheory.PicardGroup.RankOne

import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.ExteriorPower.Prod
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Invertible-Submodule Filtrations on Exterior Powers

Given a commutative ring `R` and an exact sequence `0 → L →[f] E →[g] Q → 0` of `R`-modules in
which `L` is an invertible `R`-module (`Module.Invertible R L`), this module develops the canonical
exterior-power filtration sequence
`0 → L ⊗[R] ⋀[R]^k Q →[lineWedgeMap] ⋀[R]^(k + 1) E →[map (k + 1) g] ⋀[R]^(k + 1) Q → 0`:

1. **Local vanishing of `L ⊗ kerMapSpan f k` under `consWedgeTensor`**:
   - Over a commutative ring `R`, if `L` is invertible (`[Module.Invertible R L]`), then the
     left-insertion map `exteriorPower.consWedgeTensor f k : L ⊗[R] ⋀[R]^k E →ₗ[R] ⋀[R]^(k + 1) E`
     annihilates `LinearMap.range ((kerMapSpan f k).subtype.lTensor L)`
     (`exteriorPower.consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero`,
     `exteriorPower.range_lTensor_kerMapSpan_le_ker_consWedgeTensor`), with a corollary for finite
     projective modules of constant stalk rank `1`
     (`exteriorPower.consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero_of_rankAtStalk_eq_one`).
     The proof localizes at every maximal ideal `P`, where `R_P ⊗[R] L ≃ₗ[R_P] R_P` is free of
     rank `1`, so any two factors in `LinearMap.range (f.baseChange R_P)` are scalar multiples and
     their exterior product vanishes.
2. **Canonical induced filtration homomorphism `exteriorPower.lineWedgeMap`**:
   - Combining the vanishing on `L ⊗ kerMapSpan f k`, Bourbaki's quotient equivalence
     `exteriorPower.quotientKerMapEquiv hfg hg k`, and right-exactness of tensor products
     (`LinearMap.lTensor_exact`), we obtain the canonical `R`-linear map
     `exteriorPower.lineWedgeMap hfg hg k : L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E`
     (requiring no flatness, finiteness, or injectivity hypotheses on `Q` or `f`) characterized by
     `lineWedgeMap_tmul_map` and `lineWedgeMap_tmul_ιMulti_comp`.
   - Its image equals `LinearMap.ker (exteriorPower.map (k + 1) g)`
     (`exteriorPower.range_lineWedgeMap_eq_ker_map`), giving exactness
     `exteriorPower.exact_lineWedgeMap_map` and composition vanishing
     `exteriorPower.map_comp_lineWedgeMap_eq_zero`, together with base-change naturality
     `exteriorPower.equivBaseChange_lineWedgeMap` and the rank-`1` finite projective wrapper
     `exteriorPower.exact_lineWedgeMap_map_of_rankAtStalk_eq_one`.
3. **Left-exactness (injectivity of `lineWedgeMap`)**:
   - When the short exact sequence `0 → L →[f] E →[g] Q → 0` splits (`g ∘ₗ s = LinearMap.id`),
     identifying `E ≃ₗ[R] L × Q` and projecting via `ExteriorAlgebra.prodEquivTensor` yields an
     explicit left inverse to `lineWedgeMap`, proving
     `exteriorPower.lineWedgeMap_injective_of_split` via the general product-wedge embedding.
   - When `Q` is projective (`[Module.Projective R Q]`), `Module.projective_lifting_property` yields
     a global splitting and hence `exteriorPower.lineWedgeMap_injective_of_projective`.
   - When `Q` is finite flat (`[Module.Finite R Q] [Module.Flat R Q]`), localizing at every maximal
     ideal `P` makes `R_P ⊗[R] Q` free (`Module.free_of_flat_of_isLocalRing`) and locally split,
     proving `exteriorPower.lineWedgeMap_injective_of_finite_flat` via
     `injective_of_isLocalized_maximal`.
4. **Non-vacuity and sharpness witnesses**:
   - Positive witness on the split exact sequence `0 → ℤ → ℤ × ℤ → ℤ → 0` in degrees `k = 0` and
     `k = 1`, verifying non-vanishing, exactness, and injectivity of `lineWedgeMap`.
   - Negative rank-`2` witness `0 → ℤ × ℤ →[id] ℤ × ℤ → 0 → 0`, showing `consWedgeTensor` fails to
     annihilate `(ℤ × ℤ) ⊗ kerMapSpan id 1` when the rank-`1` hypothesis on `L` is dropped.
   - Negative torsion-quotient witness `0 → ℤ →[· 2] ℤ → ZMod 2 → 0`, showing `lineWedgeMap` fails
     injectivity at `k = 1` when `Q` is not flat.

## Main declarations

* `exteriorPower.consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero`,
  `exteriorPower.range_lTensor_kerMapSpan_le_ker_consWedgeTensor`,
  `exteriorPower.consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero_of_rankAtStalk_eq_one`: vanishing
  of `consWedgeTensor f k` on `L ⊗ kerMapSpan f k` for invertible `L`.
* `exteriorPower.lineWedgeMap`, `exteriorPower.lineWedgeMap_def`,
  `exteriorPower.lineWedgeMap_comp_lTensor_map`, `exteriorPower.lineWedgeMap_tmul_map`,
  `exteriorPower.lineWedgeMap_tmul_ιMulti_comp`, `exteriorPower.lineWedgeMap_unique`,
  `exteriorPower.range_lineWedgeMap_eq_ker_map`, `exteriorPower.exact_lineWedgeMap_map`,
  `exteriorPower.map_comp_lineWedgeMap_eq_zero`, `exteriorPower.equivBaseChange_lineWedgeMap`,
  `exteriorPower.exact_lineWedgeMap_map_of_rankAtStalk_eq_one`: canonical filtration map
  `L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E` and right-exactness.
* `exteriorPower.lineWedgeMap_injective_of_split`,
  `exteriorPower.lineWedgeMap_injective_of_projective`,
  `exteriorPower.lineWedgeMap_injective_of_finite_flat`: injectivity (short exactness) under
  splitting, projectivity of `Q`, or finiteness and flatness of `Q`.
* `exteriorPower.intSplitInl`, `exteriorPower.intSplitSnd`,
  `exteriorPower.lineWedgeMap_intSplit_zero_ne_zero`,
  `exteriorPower.lineWedgeMap_intSplit_one_ne_zero`,
  `exteriorPower.lineWedgeMap_intSplit_injective`,
  `exteriorPower.consWedgeTensor_id_int_prod_comp_lTensor_kerMapSpan_ne_zero`,
  `exteriorPower.intMulTwoHom`, `exteriorPower.intToZModTwoHom`,
  `exteriorPower.not_injective_lineWedgeMap_int_zmod_two`: positive and negative sharpness
  witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace exteriorPower

/-! ### 1. Local vanishing of `L ⊗ kerMapSpan f k` under `consWedgeTensor` -/

section LocalVanishing

variable {R L E : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup E] [Module R E]

private theorem wedgeLeft_tmul_ιMulti_eq_zero_of_rank_one {A M N : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (eL : M ≃ₗ[A] A) (f : M →ₗ[A] N) {k : ℕ} (u : M) (m : Fin k → N)
    (i : Fin k) (v : M) (hv : f v = m i) :
    TauCeti.ExteriorAlgebra.wedgeLeft (f u) k (ιMulti A k m) = 0 := by
  let g : M := eL.symm 1
  have hu : u = eL u • g := by
    apply eL.injective
    simp [g]
  have hvv : v = eL v • g := by
    apply eL.injective
    simp [g]
  rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
  have hfu : f u = eL u • f g := by rw [← map_smul, ← hu]
  have hmi : m i = eL v • f g := by rw [← hv, ← map_smul, ← hvv]
  let m0 : Fin k → N := Function.update m i (f g)
  let base : Fin (k + 1) → N := Fin.cons (f g) m0
  have hstep1 : Fin.cons (f u) m =
      Function.update (Fin.cons (f g) m : Fin (k + 1) → N) 0 (eL u • f g) := by
    funext j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [hfu]
    · simp
  have hstep2 : Function.update (Fin.cons (f g) m : Fin (k + 1) → N) 0 (f g) =
      Function.update base i.succ (eL v • f g) := by
    funext j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [base, (Fin.succ_ne_zero i).symm]
    · by_cases hj : j' = i
      · subst hj; simp [base, hmi]
      · simp [base, m0, hj]
  have hstep3 : Function.update base i.succ (f g) = base := by
    funext j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [base, (Fin.succ_ne_zero i).symm]
    · by_cases hj : j' = i
      · subst hj; simp [base, m0]
      · simp [base, m0, hj]
  rw [hstep1, (ιMulti A (k + 1)).map_update_smul, hstep2, (ιMulti A (k + 1)).map_update_smul,
    hstep3]
  have h0i : base 0 = base i.succ := by
    simp only [base, m0, Fin.cons_zero, Fin.cons_succ, Function.update_self]
  rw [(ιMulti A (k + 1)).map_eq_zero_of_eq base h0i (Fin.succ_ne_zero i).symm, smul_zero, smul_zero]

private theorem equivBaseChange_wedgeLeft_tmul {A : Type*} [CommRing A] [Algebra R A]
    (x : E) (k : ℕ) (ω : ⋀[R]^k E) :
    TauCeti.exteriorPower.equivBaseChange A (k + 1)
        (TauCeti.ExteriorAlgebra.wedgeLeft ((1 : A) ⊗ₜ[R] x) k
          ((TauCeti.exteriorPower.equivBaseChange A k).symm (1 ⊗ₜ[R] ω))) =
      (1 : A) ⊗ₜ[R] TauCeti.ExteriorAlgebra.wedgeLeft x k ω := by
  have hω : ω ∈ Submodule.span R (Set.range (ιMulti R k)) := by
    rw [ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
    have hcons : Fin.cons ((1 : A) ⊗ₜ[R] x) (fun i : Fin k ↦ (1 : A) ⊗ₜ[R] m i) =
        fun j : Fin (k + 1) ↦ (1 : A) ⊗ₜ[R] (Fin.cons x m : Fin (k + 1) → E) j := by
      funext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
    rw [hcons, TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul, Finset.prod_const_one]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb, map_add, TensorProduct.tmul_add]
  | smul c a _ ha =>
    rw [TensorProduct.tmul_smul, ← algebraMap_smul A c ((1 : A) ⊗ₜ[R] a), map_smul, map_smul,
      map_smul, ha, algebraMap_smul, map_smul, TensorProduct.tmul_smul]

/-- For an invertible `R`-module `L` and any `R`-linear map `f : L →ₗ[R] E`, the left-insertion
exterior map `exteriorPower.consWedgeTensor f k` annihilates `L ⊗ kerMapSpan f k`. -/
theorem consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero [Module.Invertible R L]
    (f : L →ₗ[R] E) (k : ℕ) :
    consWedgeTensor f k ∘ₗ (kerMapSpan f k).subtype.lTensor L = 0 := by
  refine TensorProduct.ext' fun l ⟨ω, hω⟩ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply]
  refine Module.eq_zero_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] ⋀[R]^(k + 1) E)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1) _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] L) := Module.free_of_flat_of_isLocalRing
  obtain ⟨eL⟩ :=
    Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free A (A ⊗[R] L))
  change (1 : A) ⊗ₜ[R] consWedgeTensor f k (l ⊗ₜ[R] ω) = 0
  rw [consWedgeTensor_tmul, ← equivBaseChange_wedgeLeft_tmul (A := A)]
  have hzero : TauCeti.ExteriorAlgebra.wedgeLeft ((1 : A) ⊗ₜ[R] f l) k
      ((TauCeti.exteriorPower.equivBaseChange A k).symm (1 ⊗ₜ[R] ω)) = 0 := by
    rw [kerMapSpan_def] at hω
    induction hω using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨m, i, v, hv, rfl⟩ := hx
      rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul]
      have hfl : (1 : A) ⊗ₜ[R] f l = f.baseChange A ((1 : A) ⊗ₜ[R] l) := rfl
      have hfv : f.baseChange A ((1 : A) ⊗ₜ[R] v) = (1 : A) ⊗ₜ[R] m i := by
        simp [LinearMap.baseChange_tmul, hv]
      rw [hfl]
      exact wedgeLeft_tmul_ιMulti_eq_zero_of_rank_one eL (f.baseChange A) ((1 : A) ⊗ₜ[R] l)
        (fun j ↦ (1 : A) ⊗ₜ[R] m j) i ((1 : A) ⊗ₜ[R] v) hfv
    | zero => simp
    | add a b _ _ ha hb =>
      rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, add_zero]
    | smul c a _ ha =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul A c ((1 : A) ⊗ₜ[R] a), map_smul, map_smul,
        ha, smul_zero]
  rw [hzero, map_zero]

/-- For an invertible `R`-module `L` and any `R`-linear map `f : L →ₗ[R] E`, the image of
`L ⊗[R] kerMapSpan f k` in `L ⊗[R] ⋀[R]^k E` is contained in the kernel of
`exteriorPower.consWedgeTensor f k`. -/
theorem range_lTensor_kerMapSpan_le_ker_consWedgeTensor [Module.Invertible R L]
    (f : L →ₗ[R] E) (k : ℕ) :
    LinearMap.range ((kerMapSpan f k).subtype.lTensor L) ≤
      LinearMap.ker (consWedgeTensor f k) :=
  LinearMap.range_le_ker_iff.mpr (consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero f k)

/-- Rank-one finite projective specialization of
`exteriorPower.consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero`: if `L` is finite projective of
stalk rank `1` at every prime, then `consWedgeTensor f k` annihilates `L ⊗ kerMapSpan f k`. -/
theorem consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero_of_rankAtStalk_eq_one
    [Module.Finite R L] [Module.Projective R L]
    (hL : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) L p = 1)
    (f : L →ₗ[R] E) (k : ℕ) :
    consWedgeTensor f k ∘ₗ (kerMapSpan f k).subtype.lTensor L = 0 := by
  have : Module.Invertible R L := Module.Invertible.of_rankAtStalk_eq_one hL
  exact consWedgeTensor_comp_lTensor_kerMapSpan_eq_zero f k

end LocalVanishing

/-! ### 2. Induced filtration homomorphism `lineWedgeMap` and right-exactness -/

section LineWedgeMap

variable {R L E Q : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

private theorem ker_lTensor_map_eq_range_lTensor_kerMapSpan
    {f : L →ₗ[R] E} {g : E →ₗ[R] Q} (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (k : ℕ) :
    LinearMap.ker ((exteriorPower.map k g).lTensor L) =
      LinearMap.range ((kerMapSpan f k).subtype.lTensor L) := by
  have hcomp : (exteriorPower.map k g).lTensor L =
      ((quotientKerMapEquiv hfg hg k).lTensor L).toLinearMap ∘ₗ
        (kerMapSpan f k).mkQ.lTensor L := by
    refine TensorProduct.ext' fun l ω ↦ ?_
    rfl
  rw [hcomp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr ((quotientKerMapEquiv hfg hg k).lTensor L).injective)]
  exact (lTensor_exact L (LinearMap.exact_subtype_mkQ (kerMapSpan f k))
    (Submodule.mkQ_surjective (kerMapSpan f k))).linearMap_ker_eq

/-- For a right-exact sequence `L →[f] E →[g] Q → 0` with `L` invertible over `R`, the canonical
`R`-linear filtration map `L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E` induced by descending
`exteriorPower.consWedgeTensor f k` along `LinearMap.lTensor L (exteriorPower.map k g)`. -/
noncomputable def lineWedgeMap {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E :=
  (LinearMap.ker ((exteriorPower.map k g).lTensor L)).liftQ (consWedgeTensor f k)
      (by
        rw [ker_lTensor_map_eq_range_lTensor_kerMapSpan hfg hg k]
        exact range_lTensor_kerMapSpan_le_ker_consWedgeTensor f k) ∘ₗ
    (((exteriorPower.map k g).lTensor L).quotKerEquivOfSurjective
      (LinearMap.lTensor_surjective L (map_surjective hg))).symm.toLinearMap

/-- Explicit quotient-factorization definition of `exteriorPower.lineWedgeMap`. -/
theorem lineWedgeMap_def {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    lineWedgeMap hfg hg k =
      (LinearMap.ker ((exteriorPower.map k g).lTensor L)).liftQ (consWedgeTensor f k)
          (by
            rw [ker_lTensor_map_eq_range_lTensor_kerMapSpan hfg hg k]
            exact range_lTensor_kerMapSpan_le_ker_consWedgeTensor f k) ∘ₗ
        (((exteriorPower.map k g).lTensor L).quotKerEquivOfSurjective
          (LinearMap.lTensor_surjective L (map_surjective hg))).symm.toLinearMap := rfl

/-- Composing `exteriorPower.lineWedgeMap` with `(exteriorPower.map k g).lTensor L` recovers
`exteriorPower.consWedgeTensor f k`. -/
theorem lineWedgeMap_comp_lTensor_map {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    lineWedgeMap hfg hg k ∘ₗ (exteriorPower.map k g).lTensor L = consWedgeTensor f k := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, lineWedgeMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- Evaluation of `exteriorPower.lineWedgeMap` on a pure tensor `l ⊗ₜ exteriorPower.map k g ω`. -/
@[simp, grind =]
theorem lineWedgeMap_tmul_map {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ)
    (l : L) (ω : ⋀[R]^k E) :
    lineWedgeMap hfg hg k (l ⊗ₜ[R] exteriorPower.map k g ω) =
      TauCeti.ExteriorAlgebra.wedgeLeft (f l) k ω := by
  have h := LinearMap.congr_fun (lineWedgeMap_comp_lTensor_map hfg hg k) (l ⊗ₜ[R] ω)
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, consWedgeTensor_tmul] using h

/-- Evaluation of `exteriorPower.lineWedgeMap` on `l ⊗ₜ ιMulti R k (g ∘ m)`. -/
@[simp]
theorem lineWedgeMap_tmul_ιMulti_comp {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ)
    (l : L) (m : Fin k → E) :
    lineWedgeMap hfg hg k (l ⊗ₜ[R] ιMulti R k (g ∘ m)) =
      ιMulti R (k + 1) (Fin.cons (f l) m) := by
  rw [← map_apply_ιMulti, lineWedgeMap_tmul_map, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]

/-- Uniqueness of `exteriorPower.lineWedgeMap`: any `R`-linear map
`φ : L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E` satisfying
`φ (l ⊗ₜ exteriorPower.map k g ω) = wedgeLeft (f l) k ω` for all `l` and `ω` equals
`exteriorPower.lineWedgeMap hfg hg k`. -/
theorem lineWedgeMap_unique {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ)
    (φ : L ⊗[R] ⋀[R]^k Q →ₗ[R] ⋀[R]^(k + 1) E)
    (hφ : ∀ (l : L) (ω : ⋀[R]^k E),
      φ (l ⊗ₜ[R] exteriorPower.map k g ω) = TauCeti.ExteriorAlgebra.wedgeLeft (f l) k ω) :
    φ = lineWedgeMap hfg hg k := by
  refine (LinearMap.cancel_right (LinearMap.lTensor_surjective L (map_surjective hg))).mp ?_
  rw [lineWedgeMap_comp_lTensor_map]
  refine TensorProduct.ext' fun l ω ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul, consWedgeTensor_tmul] using hφ l ω

/-- The image of `exteriorPower.lineWedgeMap hfg hg k` equals the kernel of
`exteriorPower.map (k + 1) g`. -/
theorem range_lineWedgeMap_eq_ker_map {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    LinearMap.range (lineWedgeMap hfg hg k) = LinearMap.ker (exteriorPower.map (k + 1) g) := by
  have hsurj : Function.Surjective ((exteriorPower.map k g).lTensor L) :=
    LinearMap.lTensor_surjective L (map_surjective hg)
  have hrange : LinearMap.range (lineWedgeMap hfg hg k) =
      LinearMap.range (consWedgeTensor f k) := by
    rw [← lineWedgeMap_comp_lTensor_map hfg hg k, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  rw [hrange, range_consWedgeTensor_eq_kerMapSpan, ker_map_eq_kerMapSpan_of_exact hfg hg (k + 1)]

/-- For any right-exact sequence `L →[f] E →[g] Q → 0` with `L` invertible over `R`, the exterior
filtration sequence
`L ⊗[R] ⋀[R]^k Q →[lineWedgeMap hfg hg k] ⋀[R]^(k + 1) E →[map (k + 1) g] ⋀[R]^(k + 1) Q`
is exact at `⋀[R]^(k + 1) E`. -/
theorem exact_lineWedgeMap_map {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    Function.Exact (lineWedgeMap hfg hg k) (exteriorPower.map (k + 1) g) :=
  LinearMap.exact_iff.mpr (range_lineWedgeMap_eq_ker_map hfg hg k).symm

/-- Composing `exteriorPower.map (k + 1) g` with `exteriorPower.lineWedgeMap hfg hg k` is zero. -/
theorem map_comp_lineWedgeMap_eq_zero {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Invertible R L] (k : ℕ) :
    exteriorPower.map (k + 1) g ∘ₗ lineWedgeMap hfg hg k = 0 :=
  (exact_lineWedgeMap_map hfg hg k).linearMap_comp_eq_zero

/-- Rank-one finite projective specialization of `exteriorPower.exact_lineWedgeMap_map`. -/
theorem exact_lineWedgeMap_map_of_rankAtStalk_eq_one {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    [Module.Finite R L] [Module.Projective R L]
    (hL : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) L p = 1)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (k : ℕ) :
    let _ : Module.Invertible R L := Module.Invertible.of_rankAtStalk_eq_one hL
    Function.Exact (lineWedgeMap hfg hg k) (exteriorPower.map (k + 1) g) :=
  let _ : Module.Invertible R L := Module.Invertible.of_rankAtStalk_eq_one hL
  exact_lineWedgeMap_map hfg hg k

/-- Base-change naturality of `exteriorPower.lineWedgeMap` under any flat commutative `R`-algebra
`A`: `TauCeti.exteriorPower.equivBaseChange` intertwines the base-changed filtration map with the
filtration map of `A ⊗[R] L →[f.baseChange A] A ⊗[R] E →[g.baseChange A] A ⊗[R] Q`. -/
theorem equivBaseChange_lineWedgeMap {A : Type*} [CommRing A] [Algebra R A] [Module.Flat R A]
    {f : L →ₗ[R] E} {g : E →ₗ[R] Q} (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Invertible R L] (k : ℕ) (x : A ⊗[R] (L ⊗[R] ⋀[R]^k Q)) :
    let hfgA : Function.Exact (f.baseChange A) (g.baseChange A) := by
      simpa only [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact A hfg
    let hgA : Function.Surjective (g.baseChange A) := LinearMap.baseChange_surjective A hg
    TauCeti.exteriorPower.equivBaseChange A (k + 1)
        (lineWedgeMap hfgA hgA k
          (TensorProduct.map LinearMap.id
            (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap
            (TensorProduct.AlgebraTensorModule.distribBaseChange R A L (⋀[R]^k Q) x))) =
      (lineWedgeMap hfg hg k).baseChange A x := by
  intro hfgA hgA
  have hlhs_eq :
      (TauCeti.exteriorPower.equivBaseChange A (k + 1)).toLinearMap ∘ₗ
        lineWedgeMap hfgA hgA k ∘ₗ
        TensorProduct.map LinearMap.id
          (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange R A L (⋀[R]^k Q)).toLinearMap =
      (lineWedgeMap hfg hg k).baseChange A := by
    apply LinearMap.restrictScalars_injective R
    refine TensorProduct.ext' fun a y ↦ ?_
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
    | tmul l ω =>
      have hω : ω ∈ Submodule.span R (Set.range (ιMulti R k)) := by
        rw [ιMulti_span]; trivial
      induction hω using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨q, rfl⟩ := hm
        let m : Fin k → E := Function.surjInv hg ∘ q
        have hgm : g ∘ m = q := funext fun i ↦ Function.surjInv_eq hg (q i)
        have hgAm : g.baseChange A ∘ (fun i : Fin k ↦ (1 : A) ⊗ₜ[R] m i) =
            fun i : Fin k ↦ (1 : A) ⊗ₜ[R] q i := by
          funext i
          simp only [Function.comp_apply, LinearMap.baseChange_tmul]
          rw [← Function.comp_apply (f := g), hgm]
        simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply,
          TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
          LinearMap.baseChange_tmul]
        rw [← hgAm, lineWedgeMap_tmul_ιMulti_comp, ← hgm, lineWedgeMap_tmul_ιMulti_comp]
        have hcons :
            Fin.cons (f.baseChange A (a ⊗ₜ[R] l)) (fun i : Fin k ↦ (1 : A) ⊗ₜ[R] m i) =
              fun j : Fin (k + 1) ↦
                ((Fin.cons a (fun _ : Fin k ↦ (1 : A)) : Fin (k + 1) → A) j) ⊗ₜ[R]
                  ((Fin.cons (f l) m : Fin (k + 1) → E) j) := by
          funext j
          refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [LinearMap.baseChange_tmul]
        rw [hcons, TauCeti.exteriorPower.equivBaseChange_ιMulti_tmul, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one]
      | zero => simp
      | add ω₁ ω₂ _ _ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | smul c ω' _ h' =>
        simp only [TensorProduct.tmul_smul, map_smul] at h' ⊢
        rw [h']
  exact LinearMap.congr_fun hlhs_eq x

end LineWedgeMap

/-! ### 3. Injectivity under splitting, projectivity, and finiteness plus flatness -/

section Injectivity

variable {R L E Q : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

private noncomputable def splitProdEquiv {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (s : Q →ₗ[R] E) (hgs : g ∘ₗ s = LinearMap.id) :
    (L × Q) ≃ₗ[R] E :=
  LinearEquiv.ofBijective (f.coprod s) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨l₁, q₁⟩ ⟨l₂, q₂⟩ h
      have hq : q₁ = q₂ := by
        have hg' := congrArg g h
        have hgf : ∀ l : L, g (f l) = 0 := fun l ↦
          LinearMap.congr_fun hfg.linearMap_comp_eq_zero l
        have hgs' : ∀ q : Q, g (s q) = q := fun q ↦ LinearMap.congr_fun hgs q
        simpa [hgf, hgs'] using hg'
      subst hq
      have h' : f l₁ + s q₁ = f l₂ + s q₁ := h
      have hl : l₁ = l₂ := hf (add_right_cancel h')
      exact Prod.ext hl rfl
    · intro e
      have hdiff : g (e - s (g e)) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hgs, LinearMap.id_apply, sub_self]
      obtain ⟨l, hl⟩ := (hfg _).mp hdiff
      refine ⟨(l, g e), ?_⟩
      change f l + s (g e) = e
      rw [hl, sub_add_cancel]

private theorem lineWedgeMap_comp_prod_equiv_eq {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Invertible R L] (s : Q →ₗ[R] E) (hgs : g ∘ₗ s = LinearMap.id) (k : ℕ)
    (x : L ⊗[R] ⋀[R]^k Q) :
    ((splitProdEquiv hf hfg s hgs).exteriorPower (k + 1)).symm (lineWedgeMap hfg hg k x) =
      TauCeti.exteriorPower.wedgeTensor R L Q 1 k (k + 1) (Nat.add_comm 1 k)
        (TensorProduct.map (oneEquiv R L).symm.toLinearMap LinearMap.id x) := by
  let e := splitProdEquiv hf hfg s hgs
  apply (e.exteriorPower (k + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]
  | tmul l ω =>
    have hω : ω ∈ Submodule.span R (Set.range (ιMulti R k)) := by
      rw [ιMulti_span]; trivial
    induction hω using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨q, rfl⟩ := hm
      have hgsq : g ∘ (s ∘ q) = q := by
        funext i
        exact LinearMap.congr_fun hgs (q i)
      conv_lhs => rw [← hgsq]
      rw [lineWedgeMap_tmul_ιMulti_comp]
      apply Subtype.ext
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      change _ = (exteriorPower.map (k + 1) e.toLinearMap _ : ExteriorAlgebra R E)
      rw [coe_map, TauCeti.exteriorPower.coe_wedgeTensor_tmul, map_mul,
        ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ExteriorAlgebra.map_comp_map, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
      have hinl : e.toLinearMap ∘ₗ LinearMap.inl R L Q = f := by
        ext l'
        change f l' + s 0 = f l'
        simp
      have hinr : e.toLinearMap ∘ₗ LinearMap.inr R L Q = s := by
        ext q'
        change f 0 + s q' = s q'
        simp
      rw [hinl, hinr, oneEquiv_symm_apply, ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
        ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
        ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
      rfl
    | zero => simp
    | add ω₁ ω₂ _ _ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | smul c ω' _ h' =>
      simp only [TensorProduct.tmul_smul, map_smul] at h' ⊢
      rw [h']

private theorem wedgeTensor_one_injective (k : ℕ) :
    Function.Injective
      (TauCeti.exteriorPower.wedgeTensor R L Q 1 k (k + 1) (Nat.add_comm 1 k)) := by
  let ret : ⋀[R]^(k + 1) (L × Q) →ₗ[R] ⋀[R]^1 L ⊗[R] ⋀[R]^k Q :=
    TensorProduct.map (TauCeti.exteriorPower.proj R L 1) (TauCeti.exteriorPower.proj R Q k) ∘ₗ
      (GradedTensorProduct.of R (fun i ↦ ⋀[R]^i L) (fun i ↦ ⋀[R]^i Q)).symm.toLinearMap ∘ₗ
      (ExteriorAlgebra.prodEquivTensor R L Q).toLinearMap ∘ₗ
      (⋀[R]^(k + 1) (L × Q)).subtype
  have hleft : ret ∘ₗ TauCeti.exteriorPower.wedgeTensor R L Q 1 k (k + 1) (Nat.add_comm 1 k) =
      LinearMap.id := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ret, Submodule.coe_subtype,
      TauCeti.exteriorPower.coe_wedgeTensor_tmul, AlgEquiv.toLinearMap_apply]
    rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul, AlgEquiv.apply_symm_apply]
    change TensorProduct.map (TauCeti.exteriorPower.proj R L 1) (TauCeti.exteriorPower.proj R Q k)
      ((a : ExteriorAlgebra R L) ⊗ₜ[R] (b : ExteriorAlgebra R Q)) = a ⊗ₜ[R] b
    simp only [TensorProduct.map_tmul, TauCeti.exteriorPower.proj_coe]
  intro x y hxy
  have hret := congrArg ret hxy
  simpa only [← LinearMap.comp_apply, hleft, LinearMap.id_apply] using hret

/-- **Split-exact injectivity**: if `0 → L →[f] E →[g] Q → 0` is a split short exact sequence of
`R`-modules with `L` invertible, then `exteriorPower.lineWedgeMap hfg hg k` is injective for every
`k : ℕ`. -/
theorem lineWedgeMap_injective_of_split {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Invertible R L] (s : Q →ₗ[R] E) (hgs : g ∘ₗ s = LinearMap.id) (k : ℕ) :
    Function.Injective (lineWedgeMap hfg hg k) := by
  intro x y hxy
  have h1 := congrArg ((splitProdEquiv hf hfg s hgs).exteriorPower (k + 1)).symm hxy
  rw [lineWedgeMap_comp_prod_equiv_eq hf hfg hg s hgs k x,
    lineWedgeMap_comp_prod_equiv_eq hf hfg hg s hgs k y] at h1
  have h2 := wedgeTensor_one_injective (R := R) (L := L) (Q := Q) k h1
  exact (TensorProduct.congr (oneEquiv R L).symm (LinearEquiv.refl R (⋀[R]^k Q))).injective h2

/-- **Projective-quotient injectivity**: if `0 → L →[f] E →[g] Q → 0` is a short exact sequence of
`R`-modules with `L` invertible and `Q` projective, then `exteriorPower.lineWedgeMap hfg hg k` is
injective for every `k : ℕ`. -/
theorem lineWedgeMap_injective_of_projective {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Invertible R L] [Module.Projective R Q] (k : ℕ) :
    Function.Injective (lineWedgeMap hfg hg k) := by
  obtain ⟨s, hgs⟩ := Module.projective_lifting_property g LinearMap.id hg
  exact lineWedgeMap_injective_of_split hf hfg hg s hgs k

/-- **Finite-flat-quotient injectivity**: if `0 → L →[f] E →[g] Q → 0` is a short exact sequence of
`R`-modules with `L` invertible and `Q` finite flat, then `exteriorPower.lineWedgeMap hfg hg k` is
injective for every `k : ℕ`. -/
theorem lineWedgeMap_injective_of_finite_flat {f : L →ₗ[R] E} {g : E →ₗ[R] Q}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Invertible R L] [Module.Finite R Q] [Module.Flat R Q] (k : ℕ) :
    Function.Injective (lineWedgeMap hfg hg k) := by
  refine injective_of_isLocalized_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] (L ⊗[R] ⋀[R]^k Q))
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1)
    (fun P _ ↦ Localization.AtPrime P ⊗[R] ⋀[R]^(k + 1) E)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1)
    (lineWedgeMap hfg hg k) fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have hmap :
      IsLocalizedModule.map P.primeCompl
        (TensorProduct.mk R A (L ⊗[R] ⋀[R]^k Q) 1)
        (TensorProduct.mk R A (⋀[R]^(k + 1) E) 1)
        (lineWedgeMap hfg hg k) =
      ((lineWedgeMap hfg hg k).baseChange A).restrictScalars R := by
    refine IsLocalizedModule.linearMap_ext P.primeCompl
      (TensorProduct.mk R A (L ⊗[R] ⋀[R]^k Q) 1)
      (TensorProduct.mk R A (⋀[R]^(k + 1) E) 1) (LinearMap.ext fun x ↦ ?_)
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, TensorProduct.mk_apply, TensorProduct.mk_apply,
      LinearMap.baseChange_tmul]
  rw [hmap]
  change Function.Injective ((lineWedgeMap hfg hg k).baseChange A)
  have hfA : Function.Injective (f.baseChange A) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf
  have hfgA : Function.Exact (f.baseChange A) (g.baseChange A) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact A hfg
  have hgA : Function.Surjective (g.baseChange A) := LinearMap.baseChange_surjective A hg
  have : Module.Free A (A ⊗[R] Q) := Module.free_of_flat_of_isLocalRing
  have hinjA : Function.Injective (lineWedgeMap hfgA hgA k) :=
    lineWedgeMap_injective_of_projective hfA hfgA hgA k
  intro x y hxy
  have hcomp :
      TauCeti.exteriorPower.equivBaseChange A (k + 1)
          (lineWedgeMap hfgA hgA k
            (TensorProduct.map LinearMap.id
              (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap
              (TensorProduct.AlgebraTensorModule.distribBaseChange R A L (⋀[R]^k Q) x))) =
      TauCeti.exteriorPower.equivBaseChange A (k + 1)
          (lineWedgeMap hfgA hgA k
            (TensorProduct.map LinearMap.id
              (TauCeti.exteriorPower.equivBaseChange A k).symm.toLinearMap
              (TensorProduct.AlgebraTensorModule.distribBaseChange R A L (⋀[R]^k Q) y))) := by
    rw [equivBaseChange_lineWedgeMap hfg hg k x, equivBaseChange_lineWedgeMap hfg hg k y, hxy]
  have h1 := hinjA ((TauCeti.exteriorPower.equivBaseChange A (k + 1)).injective hcomp)
  have h2 := (TensorProduct.congr (LinearEquiv.refl A (A ⊗[R] L))
    (TauCeti.exteriorPower.equivBaseChange A k).symm).injective h1
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange R A L (⋀[R]^k Q)).injective h2

end Injectivity

/-! ### 4. Positive non-vacuity witness and negative sharpness counterexamples -/

section Witnesses

/-- Canonical first-coordinate inclusion `ℤ →ₗ[ℤ] ℤ × ℤ` sending `a ↦ (a, 0)`. -/
def intSplitInl : ℤ →ₗ[ℤ] ℤ × ℤ := LinearMap.inl ℤ ℤ ℤ

/-- Explicit definition of `exteriorPower.intSplitInl`. -/
theorem intSplitInl_def : intSplitInl = LinearMap.inl ℤ ℤ ℤ := rfl

/-- Pointwise evaluation of `exteriorPower.intSplitInl`. -/
@[simp, grind =]
theorem intSplitInl_apply (a : ℤ) : intSplitInl a = (a, 0) := rfl

/-- Canonical second-coordinate projection `ℤ × ℤ →ₗ[ℤ] ℤ` sending `(a, b) ↦ b`. -/
def intSplitSnd : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ

/-- Explicit definition of `exteriorPower.intSplitSnd`. -/
theorem intSplitSnd_def : intSplitSnd = LinearMap.snd ℤ ℤ ℤ := rfl

/-- Pointwise evaluation of `exteriorPower.intSplitSnd`. -/
@[simp, grind =]
theorem intSplitSnd_apply (p : ℤ × ℤ) : intSplitSnd p = p.2 := rfl

/-- Exactness of the split short exact sequence `0 → ℤ →[inl] ℤ × ℤ →[snd] ℤ → 0`. -/
theorem exact_intSplitInl_intSplitSnd : Function.Exact intSplitInl intSplitSnd := by
  rintro ⟨a, b⟩
  constructor
  · intro h
    exact ⟨a, Prod.ext rfl h.symm⟩
  · rintro ⟨c, hc⟩
    have hc2 := congrArg Prod.snd hc
    exact hc2.symm

/-- Surjectivity of `exteriorPower.intSplitSnd : ℤ × ℤ →ₗ[ℤ] ℤ`. -/
theorem surjective_intSplitSnd : Function.Surjective intSplitSnd :=
  fun b ↦ ⟨(0, b), rfl⟩

/-- Injectivity of `exteriorPower.lineWedgeMap` on the split sequence
`0 → ℤ → ℤ × ℤ → ℤ → 0` for every degree `k : ℕ`. -/
theorem lineWedgeMap_intSplit_injective (k : ℕ) :
    Function.Injective
      (lineWedgeMap exact_intSplitInl_intSplitSnd surjective_intSplitSnd k) :=
  lineWedgeMap_injective_of_projective
    (fun _ _ h ↦ (Prod.mk.inj h).1) exact_intSplitInl_intSplitSnd surjective_intSplitSnd k

/-- Positive degree-`0` witness: `lineWedgeMap` on `0 → ℤ → ℤ × ℤ → ℤ → 0` is nonzero at `k = 0`. -/
theorem lineWedgeMap_intSplit_zero_ne_zero :
    lineWedgeMap exact_intSplitInl_intSplitSnd surjective_intSplitSnd 0
      ((1 : ℤ) ⊗ₜ[ℤ] ιMulti ℤ 0 Fin.elim0) ≠ 0 := by
  intro h
  have hcomp : intSplitSnd ∘ (Fin.elim0 : Fin 0 → ℤ × ℤ) = Fin.elim0 :=
    funext fun i ↦ Fin.elim0 i
  rw [← hcomp, lineWedgeMap_tmul_ιMulti_comp] at h
  have h1 := congrArg (oneEquiv ℤ (ℤ × ℤ)) h
  change oneEquiv ℤ (ℤ × ℤ) (ιMulti ℤ 1 (Fin.cons (intSplitInl 1) Fin.elim0)) =
    oneEquiv ℤ (ℤ × ℤ) 0 at h1
  rw [oneEquiv_ιMulti, map_zero, Fin.cons_zero, intSplitInl_apply] at h1
  exact one_ne_zero (congrArg Prod.fst h1)

private def intProdDetBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.2 - q.1 * p.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by change (_ + _) * _ - _ * (_ + _) = _; ring)
    (fun _ ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by change _ * (_ + _) - (_ + _) * _ = _; ring)
    (fun _ ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private theorem isAlt_intProdDetBilin : intProdDetBilin.IsAlt :=
  fun p ↦ sub_self (p.1 * p.2)

/-- Positive degree-`1` witness: `lineWedgeMap` on `0 → ℤ → ℤ × ℤ → ℤ → 0` is nonzero at `k = 1`,
mapping `1 ⊗ₜ ιMulti ℤ 1 ![1]` to `(1, 0) ∧ (0, 1) ≠ 0` in `⋀[ℤ]^2 (ℤ × ℤ)`. -/
theorem lineWedgeMap_intSplit_one_ne_zero :
    lineWedgeMap exact_intSplitInl_intSplitSnd surjective_intSplitSnd 1
      ((1 : ℤ) ⊗ₜ[ℤ] ιMulti ℤ 1 ![(1 : ℤ)]) ≠ 0 := by
  intro h
  have hcomp : intSplitSnd ∘ ![((0 : ℤ), (1 : ℤ))] = ![(1 : ℤ)] := by
    funext i; fin_cases i; rfl
  rw [← hcomp, lineWedgeMap_tmul_ιMulti_comp] at h
  have heval := congrArg (alternatingMapLinearEquiv isAlt_intProdDetBilin.toAlternatingMap) h
  rw [alternatingMapLinearEquiv_apply_ιMulti, map_zero,
    LinearMap.IsAlt.toAlternatingMap_apply] at heval
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, intSplitInl_apply,
    intProdDetBilin, LinearMap.mk₂_apply, mul_one, mul_zero, sub_zero] at heval
  exact one_ne_zero heval

/-- Negative rank-`2` sharpness witness: for `L = E = ℤ × ℤ` (which has rank `2`, hence is not
invertible) and `f = id`, `consWedgeTensor id 1` does not annihilate `L ⊗ kerMapSpan id 1`, since
`(1, 0) ⊗ₜ ((0, 1))` maps to `(1, 0) ∧ (0, 1) ≠ 0`. -/
theorem consWedgeTensor_id_int_prod_comp_lTensor_kerMapSpan_ne_zero :
    consWedgeTensor (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) 1 ∘ₗ
      (kerMapSpan (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) 1).subtype.lTensor (ℤ × ℤ) ≠ 0 := by
  intro h
  let ω : ⋀[ℤ]^1 (ℤ × ℤ) := ιMulti ℤ 1 ![((0 : ℤ), (1 : ℤ))]
  have hω : ω ∈ kerMapSpan (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) 1 :=
    ιMulti_mem_kerMapSpan_of_mem_range 0 ⟨((0 : ℤ), (1 : ℤ)), rfl⟩
  have h0 := LinearMap.congr_fun h (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ⟨ω, hω⟩)
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply,
    consWedgeTensor_tmul_ιMulti] at h0
  have heval := congrArg (alternatingMapLinearEquiv isAlt_intProdDetBilin.toAlternatingMap) h0
  rw [alternatingMapLinearEquiv_apply_ιMulti, map_zero,
    LinearMap.IsAlt.toAlternatingMap_apply] at heval
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, LinearMap.id_apply,
    intProdDetBilin, LinearMap.mk₂_apply, mul_one, mul_zero, sub_zero] at heval
  exact one_ne_zero heval

/-- Multiplication by `2` as a `ℤ`-linear map `ℤ →ₗ[ℤ] ℤ`. -/
def intMulTwoHom : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id

/-- Explicit definition of `exteriorPower.intMulTwoHom`. -/
theorem intMulTwoHom_def : intMulTwoHom = 2 • LinearMap.id := rfl

/-- Pointwise evaluation of `exteriorPower.intMulTwoHom`. -/
@[simp, grind =]
theorem intMulTwoHom_apply (a : ℤ) : intMulTwoHom a = 2 * a := by
  simp [intMulTwoHom_def, two_smul, two_mul]

/-- Canonical quotient `ℤ`-linear map `ℤ →ₗ[ℤ] ZMod 2`. -/
def intToZModTwoHom : ℤ →ₗ[ℤ] ZMod 2 := (Int.castRingHom (ZMod 2)).toIntLinearMap

/-- Explicit definition of `exteriorPower.intToZModTwoHom`. -/
theorem intToZModTwoHom_def :
    intToZModTwoHom = (Int.castRingHom (ZMod 2)).toIntLinearMap := rfl

/-- Pointwise evaluation of `exteriorPower.intToZModTwoHom`. -/
@[simp, grind =]
theorem intToZModTwoHom_apply (a : ℤ) : intToZModTwoHom a = (a : ZMod 2) := rfl

/-- Exactness of the non-split short exact sequence `0 → ℤ →[· 2] ℤ → ZMod 2 → 0`. -/
theorem exact_intMulTwoHom_intToZModTwoHom :
    Function.Exact intMulTwoHom intToZModTwoHom := by
  intro a
  rw [intToZModTwoHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

/-- Surjectivity of `exteriorPower.intToZModTwoHom : ℤ →ₗ[ℤ] ZMod 2`. -/
theorem surjective_intToZModTwoHom : Function.Surjective intToZModTwoHom :=
  fun x ↦ ⟨(x.val : ℤ), by simp⟩

/-- Negative non-flat-quotient sharpness witness: for `0 → ℤ →[· 2] ℤ → ZMod 2 → 0`, the domain
`ℤ ⊗[ℤ] ⋀[ℤ]^1 (ZMod 2) ≃ₗ[ℤ] ZMod 2` is nonzero whereas the codomain `⋀[ℤ]^2 ℤ = 0`, so
`exteriorPower.lineWedgeMap` fails to be injective at `k = 1`. -/
theorem not_injective_lineWedgeMap_int_zmod_two :
    ¬ Function.Injective
      (lineWedgeMap exact_intMulTwoHom_intToZModTwoHom surjective_intToZModTwoHom 1) := by
  intro hinj
  let z : ℤ ⊗[ℤ] ⋀[ℤ]^1 (ZMod 2) := (1 : ℤ) ⊗ₜ[ℤ] ιMulti ℤ 1 ![(1 : ZMod 2)]
  have hz_ne : z ≠ 0 := by
    intro h0
    have h1 := congrArg (TensorProduct.lid ℤ (⋀[ℤ]^1 (ZMod 2))) h0
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h1
    have h2 := congrArg (oneEquiv ℤ (ZMod 2)) h1
    simp only [oneEquiv_ιMulti, Matrix.cons_val_zero, map_zero] at h2
    exact one_ne_zero h2
  have hcod :
      lineWedgeMap exact_intMulTwoHom_intToZModTwoHom surjective_intToZModTwoHom 1 z = 0 :=
    eq_zero_of_finrank_lt 2 (by simp) _
  exact hz_ne (hinj (hcod.trans (map_zero _).symm))

end Witnesses

end exteriorPower
