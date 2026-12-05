module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Polarization
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Primitive

/-!
# Mixed Tate Twists, Graded Monodromy Morphisms, and Polarized Limiting MHS

This module develops Tate twists `mhs.tateTwist m` of mixed Hodge structures, the shift law
`(mhs.tateTwist m).deligneSplitting p q = mhs.deligneSplitting (p + m) (q + m)` on Deligne's
bigrading, twisted mixed Hodge morphisms `N : V → V(-1)` satisfying
`N_ℂ(I^{p,q}) ⊆ I^{p - 1, q - 1}`, the induced pure weight-`k` Hodge morphisms
`Gr^W_k(N ^ r) : Gr^W_k V → (Gr^W_{k - 2r} V)(-r)`, the primitive and Lefschetz rational Hodge
substructures `P_{w + r}(N, W)` and `N ^ j (P_{w + r + 2j}(N, W))`, and the core predicate and
bundled structure (`IsPolarizedLimitingMHS`, `PolarizedLimitingMHS`) of a polarized limiting mixed
Hodge structure of weight `w`.

## Main declarations

* `TauCeti.Hodge.monodromyWeightFiltration_zero_rat`,
  `TauCeti.Hodge.rationalToComplexSubmodule_endMonodromyWeightFiltration`:
  `ℚ → ℂ` scalar-extension compatibility with `Module.End.monodromyWeightFiltration`.
* `TauCeti.Hodge.HodgeStructureOn.tateTwistOfEq`, `TauCeti.Hodge.IsRatPolarization.tateTwistOfEq`:
  weight-adjusted pure Tate twists avoiding propositional weight casts.
* `TauCeti.Hodge.IsHodgeBigrading.tateTwist`, `TauCeti.Hodge.MixedHodgeStructure.tateTwist`,
  `TauCeti.Hodge.MixedHodgeStructure.deligneSplitting_tateTwist`: `m`-th Tate twist of a mixed
  Hodge structure and Deligne bigrading shift.
* `TauCeti.Hodge.MixedHodgeStructure.twistedPowHom`,
  `TauCeti.Hodge.MixedHodgeStructure.twistedEndHom`,
  `TauCeti.Hodge.MixedHodgeStructure.map_deligneSplitting_twistedEnd_le`: `N ^ r : V → V(-r)` as a
  morphism of mixed Hodge structures shifting `I^{p,q}` to `I^{p - r, q - r}`.
* `TauCeti.Hodge.MixedHodgeStructure.isMorphism_weightFiltrationGradedMap`,
  `TauCeti.Hodge.MixedHodgeStructure.primitiveRationalSubstructure`,
  `TauCeti.Hodge.MixedHodgeStructure.lefschetzRationalSubstructure`: pure graded shift morphisms
  and primitive / Lefschetz rational Hodge substructures.
* `TauCeti.Hodge.IsPolarizedLimitingMHS`, `TauCeti.Hodge.PolarizedLimitingMHS`: polarized limiting
  mixed Hodge structures of weight `w`.
-/

public section

open scoped ComplexOrder TensorProduct

/-! ### 0. Compatibility with `TauCeti.Hodge` scalar extension and pure weight filtrations -/
namespace TauCeti.Hodge
section BaseChange
universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- Over `ℚ`, the monodromy weight filtration of `0` centered at `w` agrees with
`TauCeti.Hodge.concentratedWeightFiltration Vℚ w`. -/
@[simp] theorem monodromyWeightFiltration_zero_rat (w : ℤ) :
    (0 : Module.End ℚ Vℚ).monodromyWeightFiltration w = concentratedWeightFiltration Vℚ w := by
  funext k; rcases le_or_gt w k with h | h <;> simp [h]

private lemma rationalMapToComplex_pow (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (N : Module.End ℚ Vℚ) (n : ℕ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ (N ^ n) =
      (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, rationalMapToComplex_id]
  | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ N (N ^ n), ih]

/-- **Scalar extension (`ℚ → ℂ`) commutes with the monodromy weight filtration**: complexifying
`M_k(N, w)` yields `M_k` of `TauCeti.Hodge.rationalMapToComplex hℚ hℂ hℚ hℂ N`. -/
@[simp] theorem rationalToComplexSubmodule_endMonodromyWeightFiltration
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (N : Module.End ℚ Vℚ) (w k : ℤ) :
    rationalToComplexSubmodule hℚ hℂ (N.monodromyWeightFiltration w k) =
      Module.End.monodromyWeightFiltration (rationalMapToComplex hℚ hℂ hℚ hℂ N) w k := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  have hpiece (i j : ℕ) :
      rationalToComplexSubmodule hℚ hℂ (LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j)) =
        LinearMap.ker (Nℂ ^ (i + 1)) ⊓ LinearMap.range (Nℂ ^ j) := by
    rw [rationalToComplexSubmodule_inf, ← ker_rationalMapToComplex hℚ hℂ hℚ hℂ,
      ← range_rationalMapToComplex hℚ hℂ hℚ hℂ, rationalMapToComplex_pow, rationalMapToComplex_pow]
  apply le_antisymm
  · rw [rationalToComplexSubmodule_eq_span, Submodule.span_le]
    let preSub : Submodule ℚ Vℚ :=
      { carrier := {x | rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x) ∈
            Nℂ.monodromyWeightFiltration w k}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy ↦ by
          simpa only [Set.mem_ofPred, TensorProduct.tmul_add, map_add] using add_mem hx hy
        smul_mem' := fun q {x} hx ↦ by
          rw [Set.mem_ofPred_eq, TensorProduct.tmul_smul, ← algebraMap_smul ℂ q, map_smul]
          exact Submodule.smul_mem _ (algebraMap ℚ ℂ q) hx }
    have hle_pre : N.monodromyWeightFiltration w k ≤ preSub := by
      rw [Module.End.monodromyWeightFiltration_le_iff]; intro i j hij x hx
      have hmem := rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hx
      rw [hpiece i j] at hmem
      exact Module.End.ker_inf_range_le_monodromyWeightFiltration hij hmem
    rintro _ ⟨x, hx, rfl⟩; exact hle_pre hx
  · rw [Module.End.monodromyWeightFiltration_le_iff]; intro i j hij
    rw [← hpiece i j]
    exact rationalToComplexSubmodule_mono hℚ hℂ
      (Module.End.ker_inf_range_le_monodromyWeightFiltration hij)
end BaseChange
end TauCeti.Hodge

namespace TauCeti.Hodge

/-! ### 1. Weight-adjusted pure Tate twists -/

namespace HodgeStructureOn
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {l : ℤ}

/-- The `m`-th Tate twist of a pure weight-`l` Hodge structure, typed directly in weight `n`
whenever `l - 2 * m = n`. -/
def tateTwistOfEq (hs : HodgeStructureOn W ω l) (m n : ℤ) (h : l - 2 * m = n) :
    HodgeStructureOn W ω n where
  F p := hs.F (p + m)
  F_antitone _ _ hpq := hs.F_antitone (by omega)
  F_top := let ⟨p, hp⟩ := hs.F_top; ⟨p - m, by simpa only [sub_add_cancel] using hp⟩
  opposed p := by
    have hidx : n + 1 - p + m = l + 1 - (p + m) := by omega
    simpa only [hidx] using hs.opposed (p + m)

/-- The `p`-th Hodge filtration step of `hs.tateTwistOfEq m n h` is `hs.F (p + m)`. -/
@[simp] theorem tateTwistOfEq_F (hs : HodgeStructureOn W ω l) (m n : ℤ) (h : l - 2 * m = n)
    (p : ℤ) : (hs.tateTwistOfEq m n h).F p = hs.F (p + m) := by rw [tateTwistOfEq]

/-- The `p`-th conjugate filtration step of `hs.tateTwistOfEq m n h` is `hs.conjF (p + m)`. -/
@[simp] theorem tateTwistOfEq_conjF (hs : HodgeStructureOn W ω l) (m n : ℤ) (h : l - 2 * m = n)
    (p : ℤ) : (hs.tateTwistOfEq m n h).conjF p = hs.conjF (p + m) := by
  rw [conjF_def, conjF_def, tateTwistOfEq_F]

/-- The `p`-th Hodge piece of `hs.tateTwistOfEq m n h` is `hs.piece (p + m)`. -/
@[simp] theorem tateTwistOfEq_piece (hs : HodgeStructureOn W ω l) (m n : ℤ) (h : l - 2 * m = n)
    (p : ℤ) : (hs.tateTwistOfEq m n h).piece p = hs.piece (p + m) := by
  rw [piece_def, piece_def, tateTwistOfEq_F, tateTwistOfEq_conjF]
  exact congrArg (hs.F (p + m) ⊓ hs.conjF ·) (by omega)
end HodgeStructureOn

section RatPolTwistOfEq
universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- A rational polarization of `hs` also polarizes `hs.tateTwistOfEq m n h`. -/
theorem IsRatPolarization.tateTwistOfEq {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {l : ℤ} {hs : HodgeStructure hℂ l} {S : LinearMap.BilinForm ℚ Vℚ}
    (hS : IsRatPolarization hℚ hℂ hs S) (m n : ℤ) (h : l - 2 * m = n) :
    IsRatPolarization hℚ hℂ (hs.tateTwistOfEq m n h) S :=
  hS.of_F_eq_F_add m h.symm (fun p ↦ by simp)
end RatPolTwistOfEq

/-! ### 2. Tate twists of mixed Hodge structures and Deligne bigrading shift -/

section MixedTwist
universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

private lemma iSupIndep_shift (I : ℤ × ℤ → Submodule ℂ Vℂ) (hI : iSupIndep I) (m : ℤ) :
    iSupIndep (fun pq : ℤ × ℤ ↦ I (pq.1 + m, pq.2 + m)) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addRight (m, m)
  rw [iSupIndep_def] at hI ⊢
  intro pq
  refine (hI (e pq)).mono_right ?_
  exact iSup₂_le fun rs hrs ↦ le_iSup₂_of_le (e rs) (e.injective.ne hrs) le_rfl

/-- Shifting a Hodge bigrading by `(m, m)` yields a Hodge bigrading for `k ↦ WQ (k + 2 * m)` and
`p ↦ F (p + m)`. -/
theorem IsHodgeBigrading.tateTwist {WQ : ℤ → Submodule ℚ Vℚ} {F : ℤ → Submodule ℂ Vℂ}
    {I : ℤ × ℤ → Submodule ℂ Vℂ} (h : IsHodgeBigrading hℚ hℂ WQ F I) (m : ℤ) :
    IsHodgeBigrading hℚ hℂ (fun k ↦ WQ (k + 2 * m)) (fun p ↦ F (p + m))
      (fun pq ↦ I (pq.1 + m, pq.2 + m)) where
  iSupIndep := iSupIndep_shift I h.iSupIndep m
  rationalToComplexSubmodule_eq_iSup k := by
    rw [h.rationalToComplexSubmodule_eq_iSup (k + 2 * m)]
    refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun pq hpq ↦ ?_)
    · refine le_iSup₂_of_le (pq.1 - m, pq.2 - m) (by dsimp only; omega) ?_
      dsimp only; rw [sub_add_cancel, sub_add_cancel]
    · exact le_iSup₂_of_le (pq.1 + m, pq.2 + m) (by dsimp only; omega) le_rfl
  F_eq_iSup p := by
    rw [h.F_eq_iSup (p + m)]
    refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun pq hpq ↦ ?_)
    · refine le_iSup₂_of_le (pq.1 - m, pq.2 - m) (by dsimp only; omega) ?_
      dsimp only; rw [sub_add_cancel, sub_add_cancel]
    · exact le_iSup₂_of_le (pq.1 + m, pq.2 + m) (by dsimp only; omega) le_rfl
  map_latticeConj_le pq := by
    have hm := h.map_latticeConj_le (pq.1 + m, pq.2 + m)
    dsimp only [Prod.swap] at hm ⊢
    exact hm.trans (sup_le le_sup_left
      ((le_of_eq (congrArg (rationalToComplexSubmodule hℚ hℂ ∘ WQ) (by omega))).trans le_sup_right))

namespace MixedHodgeStructure

/-- The `m`-th Tate twist `V(m)` of a mixed Hodge structure, with `W_{V(m), k} = W_{k + 2m}` and
`F^p_{V(m)} = F^{p + m}`. -/
noncomputable def tateTwist (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    MixedHodgeStructure hℚ hℂ :=
  ofIsHodgeBigrading (mhs.isHodgeBigrading_deligneSplittingFamily.tateTwist m)
    (let ⟨k, hk⟩ := mhs.WQ_top; ⟨k - 2 * m, by simpa only [sub_add_cancel] using hk⟩)
    (let ⟨k, hk⟩ := mhs.WQ_bot; ⟨k - 2 * m, by simpa only [sub_add_cancel] using hk⟩)
    (let ⟨p, hp⟩ := mhs.F_top; ⟨p - m, by simpa only [sub_add_cancel] using hp⟩)
    (let ⟨p, hp⟩ := mhs.F_bot; ⟨p - m, by simpa only [sub_add_cancel] using hp⟩)

/-- The rational weight filtration of `mhs.tateTwist m` is `k ↦ mhs.WQ (k + 2 * m)`. -/
@[simp] theorem tateTwist_WQ (mhs : MixedHodgeStructure hℚ hℂ) (m k : ℤ) :
    (mhs.tateTwist m).WQ k = mhs.WQ (k + 2 * m) := by
  rw [tateTwist, ofIsHodgeBigrading_WQ]

/-- The Hodge filtration of `mhs.tateTwist m` is `p ↦ mhs.F (p + m)`. -/
@[simp] theorem tateTwist_F (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ) :
    (mhs.tateTwist m).F p = mhs.F (p + m) := by
  rw [tateTwist, ofIsHodgeBigrading_F]

/-- The complexified weight filtration of `mhs.tateTwist m` is `k ↦ mhs.WC (k + 2 * m)`. -/
theorem tateTwist_WC (mhs : MixedHodgeStructure hℚ hℂ) (m k : ℤ) :
    (mhs.tateTwist m).WC k = mhs.WC (k + 2 * m) := by
  rw [WC_def, tateTwist_WQ, WC_def]

/-- The conjugate Hodge filtration of `mhs.tateTwist m` is `p ↦ mhs.conjF (p + m)`. -/
@[simp] theorem tateTwist_conjF (mhs : MixedHodgeStructure hℚ hℂ) (m p : ℤ) :
    (mhs.tateTwist m).conjF p = mhs.conjF (p + m) := by
  rw [conjF_def, conjF_def, tateTwist_F]

/-- Deligne's bigrading of `V(m)` satisfies `I^{p,q}_{V(m)} = I^{p + m, q + m}_V`. -/
@[simp] theorem deligneSplitting_tateTwist (mhs : MixedHodgeStructure hℚ hℂ) (m p q : ℤ) :
    (mhs.tateTwist m).deligneSplitting p q = mhs.deligneSplitting (p + m) (q + m) := by
  rw [deligneSplitting_def, deligneSplitting_def, tateTwist_F, tateTwist_WC, tateTwist_conjF]
  have h1 : p + q + 2 * m = p + m + (q + m) := by omega
  rw [h1]
  congr 2
  refine iSup_congr fun j ↦ ?_
  rw [tateTwist_conjF, tateTwist_WC]
  have hq : q - (j : ℤ) - 1 + m = q + m - (j : ℤ) - 1 := by omega
  have hw : p + q - (j : ℤ) - 2 + 2 * m = p + m + (q + m) - (j : ℤ) - 2 := by omega
  rw [hq, hw]

/-! ### 3. Twisted mixed Hodge morphisms and graded pure shift morphisms -/

private lemma map_pow_F_le (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (r : ℕ) (p : ℤ) :
    (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ (N ^ r)) ≤ mhs.F (p - (r : ℤ)) := by
  induction r generalizing p with
  | zero =>
      rw [pow_zero, Module.End.one_eq_id, rationalMapToComplex_id, Submodule.map_id]
      exact le_of_eq (congrArg mhs.F (by omega))
  | succ r ih =>
      rw [pow_succ', Module.End.mul_eq_comp, rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ (N ^ r) N,
        Submodule.map_comp]
      refine (Submodule.map_mono (ih p)).trans ((hF _).trans ?_)
      exact le_of_eq (congrArg mhs.F (by push_cast; omega))

/-- For `N` shifting `WQ` by `-2` and `F` by `-1`, `N ^ r` is a morphism of mixed Hodge structures
`mhs ⟶ mhs.tateTwist (-r)`. -/
noncomputable def twistedPowHom (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (r : ℕ) :
    Hom mhs (mhs.tateTwist (-(r : ℤ))) where
  toRatLinearMap := N ^ r
  map_mem_WQ k x hx := by
    rw [tateTwist_WQ]
    exact Module.End.map_pow_le_of_map_sub_two_le hW r (by omega) ⟨x, hx, rfl⟩
  map_mem_F p x hx := by
    rw [tateTwist_F]
    have hm := mhs.map_pow_F_le N hF r p ⟨x, hx, rfl⟩
    simpa only [sub_eq_add_neg] using hm

/-- The underlying rational linear map of `mhs.twistedPowHom N hW hF r` is `N ^ r`. -/
@[simp] theorem twistedPowHom_toRatLinearMap (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (r : ℕ) :
    (mhs.twistedPowHom N hW hF r).toRatLinearMap = N ^ r := by rw [twistedPowHom]

/-- An endomorphism `N` shifting `WQ` by `-2` and `F` by `-1` defines a morphism of mixed Hodge
structures `V → V(-1)`. -/
noncomputable def twistedEndHom (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    Hom mhs (mhs.tateTwist (-1)) where
  toRatLinearMap := N
  map_mem_WQ k x hx := by
    rw [tateTwist_WQ]
    have hm := hW k ⟨x, hx, rfl⟩
    have heq : k - 2 = k + 2 * (-1 : ℤ) := by omega
    exact heq ▸ hm
  map_mem_F p x hx := by
    rw [tateTwist_F]
    have hm := hF p ⟨x, hx, rfl⟩
    simpa only [sub_eq_add_neg] using hm

/-- The underlying rational linear map of `mhs.twistedEndHom N hW hF` is `N`. -/
@[simp] theorem twistedEndHom_toRatLinearMap (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    (mhs.twistedEndHom N hW hF).toRatLinearMap = N := by rw [twistedEndHom]

/-- `N_ℂ` shifts Deligne's bigrading by `(-1, -1)`: `N_ℂ(I^{p,q}) ⊆ I^{p - 1, q - 1}`. -/
theorem map_deligneSplitting_twistedEnd_le (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (p q : ℤ) :
    (mhs.deligneSplitting p q).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤
      mhs.deligneSplitting (p - 1) (q - 1) := by
  simpa only [Hom.toLinearMap_def, twistedEndHom_toRatLinearMap, deligneSplitting_tateTwist,
    sub_eq_add_neg] using (mhs.twistedEndHom N hW hF).map_deligneSplitting_le p q

/-- `N_ℂ ^ r` shifts Deligne's bigrading by `(-r, -r)`. -/
theorem map_deligneSplitting_twistedPow_le (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (r : ℕ) (p q : ℤ) :
    (mhs.deligneSplitting p q).map (rationalMapToComplex hℚ hℂ hℚ hℂ (N ^ r)) ≤
      mhs.deligneSplitting (p - r) (q - r) := by
  simpa only [Hom.toLinearMap_def, twistedPowHom_toRatLinearMap, deligneSplitting_tateTwist,
    sub_eq_add_neg] using (mhs.twistedPowHom N hW hF r).map_deligneSplitting_le p q

private lemma rationalMapToComplex_ratId_eq_baseChange {U U' : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup U'] [Module ℚ U'] (g : U →ₗ[ℚ] U') :
    rationalMapToComplex (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U)
      (isBaseChange_ratId U') (isBaseChange_ratTensorMap ℂ U') g = g.baseChange ℂ := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z u =>
      rw [← rationalToComplexLinearEquiv_ratTensorMap_tmul U z u,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        rationalToComplexLinearEquiv_ratTensorMap_tmul,
        rationalToComplexLinearEquiv_ratTensorMap_tmul, LinearMap.baseChange_tmul]

private lemma gradedComplexEquiv_weightFiltrationGradedMap (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (r : ℕ) {k l : ℤ}
    (hkl : (mhs.WQ k).map (N ^ r) ≤ mhs.WQ l)
    (hkl' : (mhs.WQ (k - 1)).map (N ^ r) ≤ mhs.WQ (l - 1))
    (hWC : (mhs.WC k).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) ≤
      mhs.WC l)
    (hWC' : (mhs.WC (k - 1)).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) ≤
      mhs.WC (l - 1))
    (t : ℂ ⊗[ℚ] weightGradedRat mhs.WQ k) :
    gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone l
        ((Module.End.weightFiltrationGradedMap N mhs.WQ r k l hkl hkl').baseChange ℂ t) =
      Module.End.weightFiltrationGradedMap
        (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) mhs.WC r k l hWC hWC'
        (gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone k t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z q =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.baseChange_tmul, Module.End.weightFiltrationGradedMap_mk,
        gradedComplexEquiv_tmul_mk, gradedComplexEquiv_tmul_mk,
        Module.End.weightFiltrationGradedMap_mk]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      simp only [coe_rationalToComplexSubmoduleEquiv, LinearMap.baseChange_tmul,
        Submodule.subtype_apply, ← rationalMapToComplex_pow hℚ hℂ N,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul]

/-- **Pure graded Hodge morphism induced by `N ^ r`**: for `l - 2 * (-r) = k`, `Gr^W_k(N ^ r)` is a
rational morphism of pure weight-`k` Hodge structures `Gr^W_k V → (Gr^W_l V)(-r)`. -/
theorem isMorphism_weightFiltrationGradedMap (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ)
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (r : ℕ) {k l : ℤ} (hlk : l - 2 * (-(r : ℤ)) = k)
    (hkl : (mhs.WQ k).map (N ^ r) ≤ mhs.WQ l)
    (hkl' : (mhs.WQ (k - 1)).map (N ^ r) ≤ mhs.WQ (l - 1)) :
    HodgeStructureOn.IsMorphism (mhs.gradedHodgeStructure k)
      ((mhs.gradedHodgeStructure l).tateTwistOfEq (-(r : ℤ)) k hlk)
      (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (Module.End.weightFiltrationGradedMap N mhs.WQ r k l hkl hkl')) where
  commutes_conj x := by
    simpa only [latticeConjugation_toEquiv_apply] using
      rationalMapToComplex_commutes_conj (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (Module.End.weightFiltrationGradedMap N mhs.WQ r k l hkl hkl') x
  map_F_le p := by
    rw [rationalMapToComplex_ratId_eq_baseChange]
    have hWC : (mhs.WC k).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) ≤
        mhs.WC l := by
      rw [← rationalMapToComplex_pow hℚ hℂ N]
      exact map_rationalToComplexSubmodule_le hℚ hℂ hℚ hℂ (N ^ r) hkl
    have hWC' : (mhs.WC (k - 1)).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) ≤
        mhs.WC (l - 1) := by
      rw [← rationalMapToComplex_pow hℚ hℂ N]
      exact map_rationalToComplexSubmodule_le hℚ hℂ hℚ hℂ (N ^ r) hkl'
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, gradedHodgeStructure_F, mem_gradedF_iff] at ht
    obtain ⟨y, hyF, hy_eq⟩ := ht
    rw [HodgeStructureOn.tateTwistOfEq_F, gradedHodgeStructure_F, mem_gradedF_iff]
    refine ⟨⟨((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) y.1,
      hWC ⟨y.1, y.2, rfl⟩⟩, ?_, ?_⟩
    · change ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ r) y.1 ∈ mhs.F (p + -↑r)
      rw [← rationalMapToComplex_pow hℚ hℂ N]
      have hm := mhs.map_pow_F_le N hF r p ⟨y.1, hyF, rfl⟩
      simpa only [sub_eq_add_neg] using hm
    · rw [mhs.gradedComplexEquiv_weightFiltrationGradedMap N r hkl hkl' hWC hWC' t, ← hy_eq,
        Module.End.weightFiltrationGradedMap_mk]

/-- Source-twisted form of `isMorphism_weightFiltrationGradedMap`: for `k - 2 * r = l`,
`Gr^W_k(N ^ r)` is a pure weight-`l` Hodge morphism `(Gr^W_k V)(r) → Gr^W_l V`. -/
theorem isMorphism_weightFiltrationGradedMap_sourceTwist (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ)
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (r : ℕ) {k l : ℤ} (hkl_eq : k - 2 * (r : ℤ) = l)
    (hkl : (mhs.WQ k).map (N ^ r) ≤ mhs.WQ l)
    (hkl' : (mhs.WQ (k - 1)).map (N ^ r) ≤ mhs.WQ (l - 1)) :
    HodgeStructureOn.IsMorphism
      ((mhs.gradedHodgeStructure k).tateTwistOfEq (r : ℤ) l hkl_eq)
      (mhs.gradedHodgeStructure l)
      (rationalMapToComplex (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
        (Module.End.weightFiltrationGradedMap N mhs.WQ r k l hkl hkl')) where
  commutes_conj x :=
    (mhs.isMorphism_weightFiltrationGradedMap N hF r (by omega) hkl hkl').commutes_conj x
  map_F_le p := by
    have hm := (mhs.isMorphism_weightFiltrationGradedMap N hF r (by omega) hkl hkl').map_F_le
      (p + (r : ℤ))
    simpa only [HodgeStructureOn.tateTwistOfEq_F, add_neg_cancel_right] using hm

/-- **Primitive subspace as a rational Hodge substructure**: `P_{w + r}(N, W)` is a rational Hodge
substructure of `mhs.gradedHodgeStructure (w + r)`. -/
noncomputable def primitiveRationalSubstructure (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (w : ℤ) (r : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (mhs.gradedHodgeStructure (w + r)) where
  WQ := N.primitiveGradedPos mhs.WQ hW w r
  hodge_spanning := by
    let hm := mhs.isMorphism_weightFiltrationGradedMap N hF (r + 1)
      (k := w + r) (l := w - (r : ℤ) - 2) (by push_cast; omega)
      (Module.End.map_pow_le_of_map_sub_two_le hW (r + 1) (by push_cast; omega))
      (Module.End.map_pow_le_of_map_sub_two_le hW (r + 1) (by push_cast; omega))
    rw [Module.End.primitiveGradedPos_def, ← RationalHodgeSubstructure.ofRationalMorphismKer_WQ hm]
    exact (RationalHodgeSubstructure.ofRationalMorphismKer hm).hodge_spanning

/-- The underlying rational submodule of `mhs.primitiveRationalSubstructure N hW hF w r` is
`N.primitiveGradedPos mhs.WQ hW w r`. -/
@[simp] theorem primitiveRationalSubstructure_WQ (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (w : ℤ) (r : ℕ) :
    (mhs.primitiveRationalSubstructure N hW hF w r).WQ = N.primitiveGradedPos mhs.WQ hW w r := by
  rw [primitiveRationalSubstructure]

/-- **Lefschetz summand as a rational Hodge substructure**: `N ^ j (P_{w + r + 2j}(N, W))` is a
rational Hodge substructure of `mhs.gradedHodgeStructure (w + r)`. -/
noncomputable def lefschetzRationalSubstructure (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (w : ℤ) (r j : ℕ) :
    RationalHodgeSubstructure (isBaseChange_ratId _) (mhs.gradedHodgeStructure (w + r)) := by
  let P := mhs.primitiveRationalSubstructure N hW hF w (r + 2 * j)
  let φ := Module.End.weightFiltrationGradedMap N mhs.WQ j (w + ↑(r + 2 * j)) (w + r)
    (Module.End.map_pow_le_of_map_sub_two_le hW j (by push_cast; omega))
    (Module.End.map_pow_le_of_map_sub_two_le hW j (by push_cast; omega))
  have hφ_sub : HodgeStructureOn.IsMorphism
      (P.hodgeStructure.tateTwistOfEq (j : ℤ) (w + r) (by push_cast; omega))
      (mhs.gradedHodgeStructure (w + r))
      (rationalMapToComplex (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
        (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
          (isBaseChange_ratTensorMap ℂ _) P.WQ)
        (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) (φ ∘ₗ P.WQ.subtype)) := by
    rw [rationalMapToComplex_comp
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) P.WQ)
      (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
      (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _)
      P.WQ.subtype φ,
      rationalMapToComplex_subtype (isBaseChange_ratId _) (isBaseChange_ratTensorMap ℂ _) P.WQ]
    refine (mhs.isMorphism_weightFiltrationGradedMap_sourceTwist N hF j
      (k := w + ↑(r + 2 * j)) (l := w + r) (by push_cast; omega) _ _).comp ?_
    exact { commutes_conj := fun x ↦ P.isMorphism_subtype.commutes_conj x
            map_F_le := fun p ↦ by
              simp only [HodgeStructureOn.tateTwistOfEq_F]
              exact P.isMorphism_subtype.map_F_le (p + j) }
  exact {
    WQ := N.lefschetzSummandPos mhs.WQ hW w r j
    hodge_spanning := by
      have hrange :
          LinearMap.range (φ ∘ₗ P.WQ.subtype) = N.lefschetzSummandPos mhs.WQ hW w r j := by
        rw [LinearMap.range_comp, Submodule.range_subtype, primitiveRationalSubstructure_WQ,
          Module.End.lefschetzSummandPos_def]
      rw [← hrange, ← RationalHodgeSubstructure.ofRationalMorphismRange_WQ hφ_sub]
      exact (RationalHodgeSubstructure.ofRationalMorphismRange hφ_sub).hodge_spanning }

/-- The underlying rational submodule of `mhs.lefschetzRationalSubstructure N hW hF w r j` is
`N.lefschetzSummandPos mhs.WQ hW w r j`. -/
@[simp] theorem lefschetzRationalSubstructure_WQ (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1))
    (w : ℤ) (r j : ℕ) :
    (mhs.lefschetzRationalSubstructure N hW hF w r j).WQ =
      N.lefschetzSummandPos mhs.WQ hW w r j := by
  rw [lefschetzRationalSubstructure]

end MixedHodgeStructure
end MixedTwist

/-! ### 4. Polarized limiting mixed Hodge structures -/

section PolarizedLimiting
universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- Predicate stating that `(mhs, Q, N)` forms a **polarized limiting mixed Hodge structure** of
central weight `w : ℤ` on `(Vℤ, Vℚ, Vℂ)`. -/
structure IsPolarizedLimitingMHS (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (w : ℤ)
    (mhs : MixedHodgeStructure hℚ hℂ) (Q : LinearMap.BilinForm ℚ Vℚ)
    (N : Module.End ℚ Vℚ) : Prop where
  /-- The logarithm of monodromy `N` is nilpotent. -/
  isNilpotent_N : IsNilpotent N
  /-- The weight filtration of `mhs` is the monodromy weight filtration `M_•(N, w)`. -/
  WQ_eq : mhs.WQ = N.monodromyWeightFiltration w
  /-- `N_ℂ` shifts the Hodge filtration downward by one step: `N_ℂ(F^p) ⊆ F^{p - 1}`. -/
  map_F_le : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)
  /-- `Q` has `(-1)^w` weight symmetry over `ℚ`. -/
  symm_weight : ∀ x y, Q y x = (w.negOnePow : ℚ) * Q x y
  /-- `Q` is nondegenerate over `ℚ`. -/
  nondegenerate : Q.Nondegenerate
  /-- `N` is an infinitesimal isometry of `Q`: `Q (N x) y + Q x (N y) = 0`. -/
  infinitesimal_isometry : Q.IsInfinitesimalIsometry N
  /-- First Hodge–Riemann relation on `F`: `Q_ℂ(F^p, F^{w + 1 - p}) = 0`. -/
  orthogonal_F : ∀ p, ∀ x ∈ mhs.F p, ∀ y ∈ mhs.F (w + 1 - p),
    ratBilinFormToComplex hℚ hℂ Q x y = 0
  /-- For every `r : ℕ`, the monodromy-twisted graded Weil form `Q_r` restricts to a rational
  polarization on the primitive rational Hodge substructure `P_{w + r}(N, W)`. -/
  primitive_ratPolarization : ∀ r : ℕ,
    let hW_N : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
      WQ_eq ▸ N.map_monodromyWeightFiltration_le w
    let hOrth : Q.IsWeightOrthogonal mhs.WQ w :=
      WQ_eq ▸ infinitesimal_isometry.isWeightOrthogonal_monodromyWeightFiltration w
    let P := mhs.primitiveRationalSubstructure N hW_N map_F_le w r
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
        (isBaseChange_ratTensorMap ℂ _) P.WQ)
      P.hodgeStructure ((Q.gradedWeilForm N mhs.WQ hW_N hOrth r).restrict P.WQ)

/-- Unfolded field-by-field characterization of `IsPolarizedLimitingMHS hℚ hℂ w mhs Q N`. -/
@[grind =] theorem isPolarizedLimitingMHS_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
    {N : Module.End ℚ Vℚ} :
    IsPolarizedLimitingMHS hℚ hℂ w mhs Q N ↔
      IsNilpotent N ∧
      ∃ hWQ : mhs.WQ = N.monodromyWeightFiltration w,
      ∃ hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1),
      (∀ x y, Q y x = (w.negOnePow : ℚ) * Q x y) ∧
      Q.Nondegenerate ∧
      ∃ hIso : Q.IsInfinitesimalIsometry N,
      (∀ p, ∀ x ∈ mhs.F p, ∀ y ∈ mhs.F (w + 1 - p), ratBilinFormToComplex hℚ hℂ Q x y = 0) ∧
      ∀ r : ℕ,
        let hW_N : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
          hWQ ▸ N.map_monodromyWeightFiltration_le w
        let hOrth : Q.IsWeightOrthogonal mhs.WQ w :=
          hWQ ▸ hIso.isWeightOrthogonal_monodromyWeightFiltration w
        let P := mhs.primitiveRationalSubstructure N hW_N hF w r
        IsRatPolarization
          (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId _) P.WQ)
          (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId _)
            (isBaseChange_ratTensorMap ℂ _) P.WQ)
          P.hodgeStructure ((Q.gradedWeilForm N mhs.WQ hW_N hOrth r).restrict P.WQ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Bundled **polarized limiting mixed Hodge structure** of central weight `w` on `(Vℤ, Vℚ, Vℂ)`. -/
@[ext]
structure PolarizedLimitingMHS (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (w : ℤ) where
  /-- The underlying mixed Hodge structure. -/
  mhs : MixedHodgeStructure hℚ hℂ
  /-- The `(-1)^w`-symmetric nondegenerate rational pairing. -/
  Q : LinearMap.BilinForm ℚ Vℚ
  /-- The nilpotent monodromy logarithm endomorphism. -/
  N : Module.End ℚ Vℚ
  /-- Proof of the polarized limiting mixed Hodge structure axioms. -/
  isPolarizedLimitingMHS : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N

end PolarizedLimiting
end TauCeti.Hodge
