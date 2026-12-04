module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperCycle
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.NoetherNormalization
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Strict Positivity of Snapper Intersection Numbers and Effective Cartier Divisors

This module establishes the positivity and section-vanishing consequences of the Snapper–Kleiman
intersection theory built in `SnapperIntersection` and `SnapperCycle`:

* `AlgebraicGeometry.snapperDiff_replicate_pos_of_isAmple`: for an integral proper `k`-scheme `Z`
  over an infinite field `k` of Krull dimension `d` and an ample invertible sheaf `L`, the top
  self-intersection number `Δ_{L, …, L}(𝒪_Z)` is strictly positive.
* `AlgebraicGeometry.supportDim_effectiveCartier_eq_pred`: a nontrivial effective Cartier divisor
  on an integral locally Noetherian scheme of dimension `d + 1` locally of finite type over `k`
  has support dimension `d`.
* `AlgebraicGeometry.snapperDiff_effectiveCartier_pos`: a nontrivial effective Cartier divisor
  `I ≠ ⊤` on an integral proper `k`-scheme of dimension `d + 1` with ample `H` satisfies
  `0 < Δ_{𝒪(D), H, …, H}(𝒪_X)`.
* `AlgebraicGeometry.subsingleton_cohomology_zero_of_snapperDiff_lt_zero`,
  `AlgebraicGeometry.nonempty_iso_unit_of_ne_zero_of_snapperDiff_eq_zero`, and
  `AlgebraicGeometry.finrank_cohomology_zero_le_one_of_snapperDiff_eq_zero`: degree-based vanishing
  and triviality of global sections of invertible sheaves.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Pure-Tensor Calculus and Polynomial Coefficient Lower Bound -/

section Helpers

variable {X : Scheme.{u}}

private def trivOne (X : Scheme.{u}) (U : X.Opens) : Γ((InvertibleSheaf.trivial X).obj, U) :=
  (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))

private lemma map_trivOne {U V : X.Opens} (j : V ⟶ U) :
    (InvertibleSheaf.trivial X).obj.presheaf.map j.op (trivOne X U) = trivOne X V :=
  ((InvertibleSheaf.trivialObjIsoUnit X).inv.mapPresheaf.naturality_apply j.op
    (1 : Γ(X, U))).symm.trans (congrArg ((InvertibleSheaf.trivialObjIsoUnit X).inv.app V)
    (map_one (X.presheaf.map j.op).hom))

private lemma nonvanishingLocus_trivOne (U : X.Opens) :
    (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivOne X U) = U :=
  (Scheme.Modules.nonvanishingLocus_hom_app
    (InvertibleSheaf.trivialObjIsoUnit X).symm (1 : Γ(X, U))).trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)

private def mulPowLeft (L M : InvertibleSheaf X) {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((InvertibleSheaf.tensorPowLeft L M m).obj, U) →
      Γ((InvertibleSheaf.tensorPowLeft L M (m + d)).obj, U)
  | 0, _, _, w => w
  | d + 1, U, s, w =>
      InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
        (mulPowLeft L M d U s w)

private lemma map_mulPowLeft (L M : InvertibleSheaf X) {m : ℕ} (d : ℕ)
    {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U))
    (w : Γ((InvertibleSheaf.tensorPowLeft L M m).obj, U)) :
    (InvertibleSheaf.tensorPowLeft L M (m + d)).obj.presheaf.map j.op
        (mulPowLeft L M d U s w) =
      mulPowLeft L M d V (L.obj.presheaf.map j.op s)
        ((InvertibleSheaf.tensorPowLeft L M m).obj.presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (InvertibleSheaf.tensorProduct L
        (InvertibleSheaf.tensorPowLeft L M (m + d))).obj.presheaf.map j.op
        (InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
          (mulPowLeft L M d U s w)) = _
    rw [InvertibleSheaf.map_tmulSection, ih]; rfl

private lemma mulPowLeft_smul_right (L M : InvertibleSheaf X) {m : ℕ} (d : ℕ)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U))
    (w : Γ((InvertibleSheaf.tensorPowLeft L M m).obj, U)) :
    mulPowLeft L M d U s (r • w) = r • mulPowLeft L M d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
        (mulPowLeft L M d U s (r • w)) =
      r • InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
        (mulPowLeft L M d U s w)
    rw [ih, InvertibleSheaf.tmulSection_smul_right]

private lemma mulPowLeft_tensorPowLeftSection (L M : InvertibleSheaf X) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    mulPowLeft L M d U s (InvertibleSheaf.tensorPowLeftSection L M m U s t) =
      InvertibleSheaf.tensorPowLeftSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s
        (mulPowLeft L M d U s (InvertibleSheaf.tensorPowLeftSection L M m U s t)) =
      InvertibleSheaf.tensorPowLeftSection L M ((m + d) + 1) U s t
    rw [InvertibleSheaf.tensorPowLeftSection_succ L M (m + d) U s t]
    exact congrArg
      (InvertibleSheaf.tmulSection L (InvertibleSheaf.tensorPowLeft L M (m + d)) U s) ih

private def tmulList (M : InvertibleSheaf X) :
    (ℓ : List (Γ(M.obj, ⊤))) →
      Γ((InvertibleSheaf.tensorPowLeft M (InvertibleSheaf.trivial X) ℓ.length).obj, ⊤)
  | [] => trivOne X ⊤
  | x :: xs =>
      InvertibleSheaf.tmulSection M
        (InvertibleSheaf.tensorPowLeft M (InvertibleSheaf.trivial X) xs.length) ⊤ x
        (tmulList M xs)

private lemma map_tmulList (M : InvertibleSheaf X) (U : X.Opens) (s₀U : Γ(M.obj, U))
    (ℓ : List (Γ(M.obj, ⊤) × Γ(X, U)))
    (hℓ : ∀ p ∈ ℓ, M.obj.presheaf.map U.leTop.op p.1 = p.2 • s₀U) :
    (InvertibleSheaf.tensorPowLeft M (InvertibleSheaf.trivial X)
        (ℓ.map Prod.fst).length).obj.presheaf.map U.leTop.op
        (tmulList M (ℓ.map Prod.fst)) =
      (ℓ.map Prod.snd).prod •
        InvertibleSheaf.tensorPowLeftSection M (InvertibleSheaf.trivial X)
          (ℓ.map Prod.fst).length U s₀U (trivOne X U) := by
  induction ℓ with
  | nil =>
    change (InvertibleSheaf.trivial X).obj.presheaf.map U.leTop.op (trivOne X ⊤) =
      (1 : Γ(X, U)) •
        InvertibleSheaf.tensorPowLeftSection M (InvertibleSheaf.trivial X) 0 U s₀U (trivOne X U)
    rw [one_smul, InvertibleSheaf.tensorPowLeftSection_zero]
    exact map_trivOne U.leTop
  | cons p ps ih =>
    have hp : M.obj.presheaf.map U.leTop.op p.1 = p.2 • s₀U := hℓ p List.mem_cons_self
    have hps : ∀ q ∈ ps, M.obj.presheaf.map U.leTop.op q.1 = q.2 • s₀U :=
      fun q hq ↦ hℓ q (List.mem_cons_of_mem p hq)
    change (InvertibleSheaf.tensorProduct M
        (InvertibleSheaf.tensorPowLeft M (InvertibleSheaf.trivial X)
          (ps.map Prod.fst).length)).obj.presheaf.map U.leTop.op
        (InvertibleSheaf.tmulSection M
          (InvertibleSheaf.tensorPowLeft M (InvertibleSheaf.trivial X)
            (ps.map Prod.fst).length) ⊤ p.1 (tmulList M (ps.map Prod.fst))) =
      (p.2 * (ps.map Prod.snd).prod) •
        InvertibleSheaf.tensorPowLeftSection M (InvertibleSheaf.trivial X)
          ((ps.map Prod.fst).length + 1) U s₀U (trivOne X U)
    rw [InvertibleSheaf.tensorPowLeftSection_succ, InvertibleSheaf.map_tmulSection, hp, ih hps,
      InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right, smul_smul]
    rfl

private lemma eqToIso_tensorPowLeft_map {L M : InvertibleSheaf X} {m n : ℕ} (h : m = n)
    (U : X.Opens) (u : Γ((InvertibleSheaf.tensorPowLeft L M m).obj, ⊤)) :
    (InvertibleSheaf.tensorPowLeft L M n).obj.presheaf.map U.leTop.op
        ((eqToIso (congrArg (fun k ↦ (InvertibleSheaf.tensorPowLeft L M k).obj) h)).hom.app ⊤ u) =
      (eqToIso (congrArg (fun k ↦ (InvertibleSheaf.tensorPowLeft L M k).obj) h)).hom.app U
        ((InvertibleSheaf.tensorPowLeft L M m).obj.presheaf.map U.leTop.op u) := by
  subst h; rfl

private lemma eqToIso_tensorPowLeft_section {L M : InvertibleSheaf X} {m n : ℕ} (h : m = n)
    (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    (eqToIso (congrArg (fun k ↦ (InvertibleSheaf.tensorPowLeft L M k).obj) h)).hom.app U
        (r • InvertibleSheaf.tensorPowLeftSection L M m U s t) =
      r • InvertibleSheaf.tensorPowLeftSection L M n U s t := by
  subst h; rfl

private lemma coeff_top_pos_of_pow_le_eval (P : Polynomial ℚ) (d C r₀ : ℕ)
    (hdeg : P.natDegree ≤ d) (hC : 1 ≤ C)
    (hbound : ∀ r : ℕ, r₀ ≤ r → ((r + 1 : ℕ) : ℚ) ^ d ≤ P.eval ((C * r : ℕ) : ℚ)) :
    0 < P.coeff d := by
  have heval (x : ℚ) :
      P.eval x = P.coeff d * x ^ d + ∑ j ∈ Finset.range d, P.coeff j * x ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm]
  cases d with
  | zero =>
    have h0 := hbound r₀ le_rfl
    rw [heval, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, pow_zero, mul_one] at h0
    linarith
  | succ d' =>
    by_contra hle
    push Not at hle
    let B : ℚ := ∑ j ∈ Finset.range (d' + 1), |P.coeff j|
    let r : ℕ := max r₀ 1 + Nat.ceil (B * (C : ℚ) ^ d') + 1
    have hr0 : r₀ ≤ r := by omega
    have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hC1 : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
    have hx1 : (1 : ℚ) ≤ ((C * r : ℕ) : ℚ) := by
      push_cast
      nlinarith
    have hsum_le :
        (∑ j ∈ Finset.range (d' + 1), P.coeff j * ((C * r : ℕ) : ℚ) ^ j) ≤
          B * ((C * r : ℕ) : ℚ) ^ d' := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjd : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hxpow : ((C * r : ℕ) : ℚ) ^ j ≤ ((C * r : ℕ) : ℚ) ^ d' :=
        pow_le_pow_right₀ hx1 hjd
      have hpos : 0 ≤ ((C * r : ℕ) : ℚ) ^ j := pow_nonneg (by linarith) j
      calc P.coeff j * ((C * r : ℕ) : ℚ) ^ j
          ≤ |P.coeff j| * ((C * r : ℕ) : ℚ) ^ j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hpos
        _ ≤ |P.coeff j| * ((C * r : ℕ) : ℚ) ^ d' :=
            mul_le_mul_of_nonneg_left hxpow (abs_nonneg _)
    have htop_nonpos : P.coeff (d' + 1) * ((C * r : ℕ) : ℚ) ^ (d' + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (pow_nonneg (by linarith) _)
    have hr_le : ((r : ℚ) ^ (d' + 1)) ≤ B * ((C * r : ℕ) : ℚ) ^ d' := by
      have h1 : (r : ℚ) ^ (d' + 1) ≤ ((r + 1 : ℕ) : ℚ) ^ (d' + 1) := by
        refine pow_le_pow_left₀ (by linarith) ?_ _
        push_cast; linarith
      have h2 := hbound r hr0
      rw [heval] at h2
      linarith
    have hpow_pos : (0 : ℚ) < (r : ℚ) ^ d' := pow_pos (by linarith) d'
    have hr_le' : (r : ℚ) * (r : ℚ) ^ d' ≤ (B * (C : ℚ) ^ d') * (r : ℚ) ^ d' := by
      have hcast : ((C * r : ℕ) : ℚ) ^ d' = (C : ℚ) ^ d' * (r : ℚ) ^ d' := by
        push_cast; rw [mul_pow]
      rw [hcast, ← mul_assoc] at hr_le
      simpa [pow_succ'] using hr_le
    have hr_lt : (r : ℚ) ≤ B * (C : ℚ) ^ d' := le_of_mul_le_mul_right hr_le' hpow_pos
    have hceil : B * (C : ℚ) ^ d' ≤ (Nat.ceil (B * (C : ℚ) ^ d') : ℚ) := Nat.le_ceil _
    have hbig : (Nat.ceil (B * (C : ℚ) ^ d') : ℚ) + 1 ≤ (r : ℚ) := by
      have : Nat.ceil (B * (C : ℚ) ^ d') + 1 ≤ r := by omega
      exact_mod_cast this
    linarith

private lemma prod_finRange_eq_finset_prod {R : Type*} [CommMonoid R] {d : ℕ} (f : Fin d → R) :
    ((List.finRange d).map f).prod = ∏ i : Fin d, f i := by
  rw [← List.prod_toFinset f (List.nodup_finRange d)]
  congr 1
  ext i
  simp

private lemma nontrivial_of_nonempty_spec {R : CommRingCat.{u}} (h : Nonempty (Spec R)) :
    Nontrivial R := by
  obtain ⟨p⟩ := h
  refine ⟨⟨0, 1, fun h01 ↦ p.isPrime.ne_top ?_⟩⟩
  exact p.asIdeal.eq_top_of_isUnit_mem (h01 ▸ p.asIdeal.zero_mem) isUnit_one

end Helpers

/-! ### 2. Strict Positivity of Top Ample Self-Intersection Numbers -/

section TopAmplePositivity

variable (k : Type u) [Field k]

/-- **Strict positivity of top ample self-intersection numbers**: on an integral proper `k`-scheme
`Z` over an infinite field `k` of Krull dimension `d`, every ample invertible sheaf `L` satisfies
`0 < Δ_{L, …, L}(𝒪_Z)`. -/
theorem snapperDiff_replicate_pos_of_isAmple [Infinite k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsProper (Z ↘ Spec (.of k))] [IsIntegral Z]
    {d : ℕ} (hdim : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (L : InvertibleSheaf Z) (hL : L.IsAmple) :
    0 < snapperDiff k (List.replicate d L) (𝟙_ Z.Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
  have _ : IsLocallyNoetherian Z := inferInstance
  have _ : CompactSpace Z := (InvertibleSheaf.isAmple_iff.mp hL).compactSpace
  have _ : QuasiSeparatedSpace Z := (InvertibleSheaf.isAmple_iff.mp hL).quasiSeparatedSpace
  have _ : (𝟙_ Z.Modules).IsCoherent := inferInstance
  -- Step 1: pick an affine nonvanishing locus `U = Z_s` containing the generic point of `Z`.
  obtain ⟨m, hm_pos, hs_all⟩ :=
    (InvertibleSheaf.isAmple_iff.mp hL).exists_pos_forall_mk_eq (genericPoint Z)
  let L₁ : InvertibleSheaf Z := L.npow m
  obtain ⟨s, hxU, hU⟩ := hs_all L₁ (InvertibleSheaf.mk_npow L m)
  let U : Z.Opens := L₁.obj.nonvanishingLocus s
  have hU_nonempty : Nonempty (Spec Γ(Z, U)) :=
    ⟨hU.isoSpec.hom ⟨genericPoint Z, hxU⟩⟩
  have _ : Nontrivial Γ(Z, U) := nontrivial_of_nonempty_spec hU_nonempty
  -- Step 2: equip `Γ(Z, U)` with its `k`-algebra structure compatible with
  -- `baseRingToGlobalSections`.
  let φ : CommRingCat.of k ⟶ Γ(Z, U) :=
    Spec.preimage (hU.fromSpec ≫ (Z ↘ Spec (.of k)))
  have hφ_spec : Spec.map φ = hU.fromSpec ≫ (Z ↘ Spec (.of k)) := Spec.map_preimage _
  have hφ_apply (c : k) :
      φ.hom c = Z.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections k Z c) := by
    have htop := congrArg Scheme.Hom.appTop hφ_spec
    have hnat : (Spec.map φ).appTop =
        (Scheme.ΓSpecIso (.of k)).hom ≫ φ ≫ (Scheme.ΓSpecIso Γ(Z, U)).inv := by
      have h1 := Scheme.ΓSpecIso_naturality φ
      rw [← Iso.eq_comp_inv] at h1
      rw [← Category.assoc]
      exact h1
    have hcomp : (hU.fromSpec ≫ (Z ↘ Spec (.of k))).appTop =
        (Z ↘ Spec (.of k)).appTop ≫ hU.fromSpec.appTop := rfl
    have hfrom : hU.fromSpec.appTop =
        Z.presheaf.map U.leTop.op ≫ (Scheme.ΓSpecIso Γ(Z, U)).inv := by
      change hU.fromSpec.app ⊤ = _
      rw [hU.fromSpec_app_of_le ⊤ le_top]
      change Z.presheaf.map U.leTop.op ≫ (Scheme.ΓSpecIso Γ(Z, U)).inv ≫
        (Spec _).presheaf.map (𝟙 (op ⊤)) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hnat, hcomp, hfrom] at htop
    have hφ_eq : φ = (Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appTop ≫
        Z.presheaf.map U.leTop.op := by
      have hcancel := congrArg (fun f ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ f ≫
        (Scheme.ΓSpecIso Γ(Z, U)).hom) htop
      simpa [Category.assoc] using hcancel
    rw [hφ_eq]
    change Z.presheaf.map U.leTop.op
      ((Z ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) = _
    rw [← Scheme.Modules.baseRingToGlobalSections_apply k Z c]
  let _ : Algebra k Γ(Z, U) := φ.hom.toAlgebra
  have hft_spec : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ_spec]; infer_instance
  have _ : Algebra.FiniteType k Γ(Z, U) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp hft_spec
  -- Step 3: Noether normalization on `Γ(Z, U)` produces `d` algebraically independent elements.
  have hdimU : ringKrullDim Γ(Z, U) = (d : WithBot ℕ∞) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hopen := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (Z ↘ Spec (.of k)) hU.fromSpec.isOpenEmbedding
    exact hopen.trans hdim
  obtain ⟨s_dim, g₀, hg₀_inj, hg₀_int⟩ := exists_integral_inj_algHom_of_fg k Γ(Z, U)
  have hs_dim : s_dim = d := by
    have hring := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      g₀.toRingHom hg₀_inj hg₀_int
    rw [hdimU, Nat.card_fin] at hring
    exact_mod_cast hring.symm
  let g : MvPolynomial (Fin d) k →ₐ[k] Γ(Z, U) :=
    g₀.comp (MvPolynomial.rename (finCongr hs_dim.symm))
  have hg_inj : Function.Injective g :=
    hg₀_inj.comp (MvPolynomial.rename_injective _ (finCongr hs_dim.symm).injective)
  let a : Fin d → Γ(Z, U) := fun i ↦ g (MvPolynomial.X i)
  -- Step 4: clear denominators of `a i` using `exists_tensorPowLeftSection_nonvanishingLocus_eq`.
  let sU : Γ(L₁.obj, U) := L₁.obj.presheaf.map U.leTop.op s
  have hext (i : Fin d) :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L₁
      (InvertibleSheaf.trivial Z) s (a i • trivOne Z U)
  choose ki hki_pos ui hui _ using hext
  let K : ℕ := (Finset.univ.sup ki) + 1
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hki_le (i : Fin d) : ki i ≤ K :=
    (Finset.le_sup (f := ki) (Finset.mem_univ i)).trans (Nat.le_succ _)
  let M₀ : InvertibleSheaf Z := InvertibleSheaf.tensorPowLeft L₁ (InvertibleSheaf.trivial Z) K
  let s₀ : Γ(M₀.obj, ⊤) :=
    InvertibleSheaf.tensorPowLeftSection L₁ (InvertibleSheaf.trivial Z) K ⊤ s (trivOne Z ⊤)
  let s₀U : Γ(M₀.obj, U) := M₀.obj.presheaf.map U.leTop.op s₀
  have hs₀U_eq : s₀U =
      InvertibleSheaf.tensorPowLeftSection L₁ (InvertibleSheaf.trivial Z) K U sU (trivOne Z U) := by
    dsimp only [s₀U, s₀]
    rw [InvertibleSheaf.map_tensorPowLeftSection, map_trivOne]
  let v (i : Fin d) : Γ(M₀.obj, ⊤) :=
    (eqToIso (congrArg (fun n ↦
      (InvertibleSheaf.tensorPowLeft L₁ (InvertibleSheaf.trivial Z) n).obj)
      (Nat.add_sub_of_le (hki_le i)))).hom.app ⊤
      (mulPowLeft L₁ (InvertibleSheaf.trivial Z) (K - ki i) ⊤ s (ui i))
  have hv_res (i : Fin d) : M₀.obj.presheaf.map U.leTop.op (v i) = a i • s₀U := by
    dsimp only [v]
    rw [eqToIso_tensorPowLeft_map (Nat.add_sub_of_le (hki_le i)), map_mulPowLeft, hui i,
      InvertibleSheaf.tensorPowLeftSection_smul_right, mulPowLeft_smul_right,
      mulPowLeft_tensorPowLeftSection, hs₀U_eq]
    exact eqToIso_tensorPowLeft_section (Nat.add_sub_of_le (hki_le i)) U (a i) sU (trivOne Z U)
  have hs₀U_nv : M₀.obj.nonvanishingLocus s₀U = U := by
    rw [hs₀U_eq, InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos L₁
      (InvertibleSheaf.trivial Z) hK_pos U sU (trivOne Z U), nonvanishingLocus_trivOne]
    change L₁.obj.nonvanishingLocus (L₁.obj.presheaf.map U.leTop.op s) ⊓ U = U
    rw [Scheme.Modules.nonvanishingLocus_map, inf_idem, inf_idem]
  -- Step 5: for every `r : ℕ`, construct `(r + 1)^d` `k`-linearly independent sections in degree
  -- `m * K * (d + 1) * r`.
  have hM₀_mk : LineBundleClass.mk M₀ = LineBundleClass.mk L ^ (m * K) := by
    dsimp only [M₀]
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow L m, ← pow_mul]
  have hfinrank_ge (r : ℕ) :
      (r + 1) ^ d ≤
        Module.finrank k
          (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj) 0) := by
    let N : ℕ := (d + 1) * r
    let MN : InvertibleSheaf Z := InvertibleSheaf.tensorPowLeft M₀ (InvertibleSheaf.trivial Z) N
    have hMN_mk :
        LineBundleClass.mk MN =
          LineBundleClass.mk (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)) := by
      dsimp only [MN]
      rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one, hM₀_mk,
        InvertibleSheaf.mk_zpow, zpow_natCast, ← pow_mul]
      congr 1
      dsimp only [N]
      ring
    obtain ⟨eN⟩ := LineBundleClass.mk_eq_mk_iff.mp hMN_mk
    let eMod : MN.obj ≅
        (𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj :=
      eN ≪≫ (λ_ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj).symm
    have _ : (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj.IsFinitePresentation :=
      ((InvertibleSheaf.toFiniteLocallyFree Z).obj _).property.2
    have _ : ((𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left (𝟙_ Z.Modules) _
    have _ : FiniteDimensional k
        (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj) 0) :=
      serre_finiteness_of_isAmple (R := k) L hL _ 0
    have hfin_eq :
        Module.finrank k Γ(MN.obj, ⊤) =
          Module.finrank k
            (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj) 0) := by
      rw [← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k,
        Scheme.Modules.finrank_cohomology_congr k eMod 0]
    let eSec : Γ(MN.obj, ⊤) ≃ₗ[k]
        Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((m * K * (d + 1) * r : ℕ) : ℤ)).obj) 0 :=
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv k Z _).symm.trans
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eMod 0)
    have _ : Module.Finite k Γ(MN.obj, ⊤) :=
      Module.Finite.equiv eSec.symm
    rw [← hfin_eq]
    let pairList (α : Fin d → Fin (r + 1)) : List (Γ(M₀.obj, ⊤) × Γ(Z, U)) :=
      (List.finRange d).flatMap (fun i ↦
        List.replicate (α i).1 (v i, a i) ++ List.replicate (r - (α i).1) (s₀, 1)) ++
        List.replicate r (s₀, 1)
    have hpair_len (α : Fin d → Fin (r + 1)) :
        ((pairList α).map Prod.fst).length = N := by
      rw [List.length_map]
      dsimp only [pairList, N]
      rw [List.length_append, List.length_replicate, List.length_flatMap]
      have hinner :
          ((List.finRange d).map (fun i ↦
            (List.replicate (α i).1 (v i, a i) ++
              List.replicate (r - (α i).1) (s₀, 1)).length)).sum = d * r := by
        have hconst :
            (List.finRange d).map (fun i ↦
              (List.replicate (α i).1 (v i, a i) ++
                List.replicate (r - (α i).1) (s₀, 1)).length) =
              List.replicate d r := by
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate,
            List.length_append, List.length_replicate]
          have hle : (α ⟨j, by simpa using hj₁⟩).1 ≤ r := Nat.lt_succ_iff.mp (α _).2
          omega
        rw [hconst, List.sum_replicate, smul_eq_mul]
      rw [hinner]
      ring
    have hpair_res (α : Fin d → Fin (r + 1)) :
        ∀ p ∈ pairList α, M₀.obj.presheaf.map U.leTop.op p.1 = p.2 • s₀U := by
      intro p hp
      simp only [pairList, List.mem_append, List.mem_flatMap, List.mem_replicate] at hp
      rcases hp with ⟨i, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩
      · exact hv_res i
      · rw [one_smul]
      · rw [one_smul]
    have hpair_prod (α : Fin d → Fin (r + 1)) :
        ((pairList α).map Prod.snd).prod =
          g (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k)) := by
      have h1 : ((pairList α).map Prod.snd).prod = ∏ i : Fin d, (a i) ^ (α i).1 := by
        have hprod_flatMap : ∀ (l : List (Fin d)) (f : Fin d → List Γ(Z, U)),
            (l.flatMap f).prod = (l.map fun i ↦ (f i).prod).prod := by
          intro l f
          induction l with
          | nil => simp
          | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]
        dsimp only [pairList]
        rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, one_pow,
          mul_one, List.map_flatMap, hprod_flatMap]
        have hmap :
            (List.finRange d).map (fun i ↦
              ((List.replicate (α i).1 (v i, a i) ++
                List.replicate (r - (α i).1) (s₀, 1)).map Prod.snd).prod) =
              (List.finRange d).map (fun i ↦ (a i) ^ (α i).1) := by
          refine List.map_congr_left fun i _ ↦ ?_
          rw [List.map_append, List.prod_append, List.map_replicate, List.map_replicate,
            List.prod_replicate, List.prod_replicate, one_pow, mul_one]
        rw [hmap, prod_finRange_eq_finset_prod]
      rw [h1, MvPolynomial.monic_monomial_eq, map_finsuppProd]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow]
      rfl
    let σ (α : Fin d → Fin (r + 1)) : Γ(MN.obj, ⊤) :=
      (eqToIso (congrArg (fun n ↦
        (InvertibleSheaf.tensorPowLeft M₀ (InvertibleSheaf.trivial Z) n).obj)
        (hpair_len α))).hom.app ⊤ (tmulList M₀ ((pairList α).map Prod.fst))
    have hσ_res (α : Fin d → Fin (r + 1)) :
        MN.obj.presheaf.map U.leTop.op (σ α) =
          g (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k)) •
            InvertibleSheaf.tensorPowLeftSection M₀ (InvertibleSheaf.trivial Z) N U s₀U
              (trivOne Z U) := by
      dsimp only [σ, MN]
      rw [eqToIso_tensorPowLeft_map (hpair_len α),
        map_tmulList M₀ U s₀U (pairList α) (hpair_res α), hpair_prod α]
      exact eqToIso_tensorPowLeft_section (hpair_len α) U _ s₀U (trivOne Z U)
    have hσ_li : LinearIndependent k σ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hres := congrArg (MN.obj.presheaf.map U.leTop.op) hc
      rw [map_zero, map_sum] at hres
      have hterm (α : Fin d → Fin (r + 1)) :
          MN.obj.presheaf.map U.leTop.op (c α • σ α) =
            (algebraMap k Γ(Z, U) (c α) *
              g (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k))) •
              InvertibleSheaf.tensorPowLeftSection M₀ (InvertibleSheaf.trivial Z) N U s₀U
                (trivOne Z U) := by
        change MN.obj.presheaf.map U.leTop.op
            (Scheme.Modules.baseRingToGlobalSections k Z (c α) • σ α) = _
        rw [Scheme.Modules.map_smul, ← hφ_apply (c α), hσ_res α, smul_smul]
        rfl
      have hsum_eq :
          (g (∑ α : Fin d → Fin (r + 1),
              c α • MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k))) •
            InvertibleSheaf.tensorPowLeftSection M₀ (InvertibleSheaf.trivial Z) N U s₀U
              (trivOne Z U) = 0 := by
        rw [map_sum, Finset.sum_smul]
        refine Eq.trans ?_ hres
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hterm α, Algebra.smul_def, map_mul, AlgHom.commutes]
      have hnv_aux : ∀ n : ℕ,
          U ≤ (InvertibleSheaf.tensorPowLeft M₀ (InvertibleSheaf.trivial Z) n).obj.nonvanishingLocus
            (InvertibleSheaf.tensorPowLeftSection M₀ (InvertibleSheaf.trivial Z) n U s₀U
              (trivOne Z U)) := by
        intro n
        cases n with
        | zero =>
          rw [InvertibleSheaf.tensorPowLeftSection_zero]
          exact (nonvanishingLocus_trivOne U).ge
        | succ n' =>
          rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos M₀
            (InvertibleSheaf.trivial Z) (Nat.succ_pos n') U s₀U (trivOne Z U),
            hs₀U_nv, nonvanishingLocus_trivOne, inf_idem]
      have hnvN : U ≤ MN.obj.nonvanishingLocus
          (InvertibleSheaf.tensorPowLeftSection M₀ (InvertibleSheaf.trivial Z) N U s₀U
            (trivOne Z U)) :=
        hnv_aux N
      have hg0 :
          g (∑ α : Fin d → Fin (r + 1),
            c α • MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k)) = 0 := by
        refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnvN ?_
        dsimp only
        rw [zero_smul]
        exact hsum_eq
      have hpoly0 :
          (∑ α : Fin d → Fin (r + 1),
            c α • MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : k)) = 0 :=
        hg_inj (hg0.trans (map_zero g).symm)
      intro α₀
      have hmon_inj : Function.Injective (fun α : Fin d → Fin (r + 1) ↦
          Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) := by
        intro α₁ α₂ hα
        have h1 : (fun i ↦ (α₁ i).1) = (fun i ↦ (α₂ i).1) :=
          Finsupp.equivFunOnFinite.symm.injective hα
        funext i
        exact Fin.ext (congrFun h1 i)
      have hcoeff := congrArg
        (MvPolynomial.lcoeff k (Finsupp.equivFunOnFinite.symm fun i ↦ (α₀ i).1)) hpoly0
      simp only [map_zero, map_sum, map_smul, MvPolynomial.lcoeff_apply,
        MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
      rw [Finset.sum_eq_single α₀] at hcoeff
      · simpa using hcoeff
      · intro α _ hne
        exact ite_eq_right fun heq ↦ (hne (hmon_inj heq)).elim
      · intro hnot
        exact (hnot (Finset.mem_univ α₀)).elim
    have hcard := hσ_li.fintype_card_le_finrank
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  -- Step 6: compare with the Hilbert polynomial for sufficiently large `r` via Serre vanishing.
  let C : ℕ := m * K * (d + 1)
  have hC_pos : 1 ≤ C := by
    dsimp only [C]
    exact Nat.mul_pos (Nat.mul_pos hm_pos hK_pos) (Nat.succ_pos d)
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_isAmple (R := k) L hL (𝟙_ Z.Modules)
  obtain ⟨D, hD⟩ := hasQuasicoherentCohomologicalDim_of_isProper_of_isAmple (R := k) L hL
  let r₀ : ℕ := Int.toNat (max m₀ 0)
  have hsupport_unit : supportDim (𝟙_ Z.Modules) ≤ (d : WithBot ℕ∞) := by
    rw [← hdim]
    exact (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
  have hbound (r : ℕ) (hr : r₀ ≤ r) :
      ((r + 1 : ℕ) : ℚ) ^ d ≤
        (hilbertPoly k d (𝟙_ Z.Modules) L).eval ((C * r : ℕ) : ℚ) := by
    have hCr_ge : m₀ ≤ ((C * r : ℕ) : ℤ) := by
      have h1 : r₀ ≤ C * r := hr.trans (Nat.le_mul_of_pos_left r hC_pos)
      have h2 : m₀ ≤ (r₀ : ℤ) := by
        dsimp only [r₀]
        omega
      omega
    have heval := hilbertPoly_eval_int k L hL d (𝟙_ Z.Modules) hsupport_unit L ((C * r : ℕ) : ℤ)
    rw [Int.cast_natCast] at heval
    rw [heval]
    have hsub : ∀ i : ℕ, 0 < i →
        Subsingleton (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) i) :=
      hm₀ ((C * r : ℕ) : ℤ) hCr_ge
    have _ : ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj).IsQuasicoherent :=
      inferInstance
    have hvan : ∀ i : ℕ, D + 1 ≤ i →
        Subsingleton (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) i) :=
      fun i hi ↦ hD _ i hi
    have heul :
        sheafChi k ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) =
          (Module.finrank k
            (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) 0) : ℤ) := by
      rw [sheafChi_eq_eulerCharBelow k _ (D + 1) hvan]
      have hbelow : ∀ n : ℕ,
          Scheme.Modules.eulerCharBelow k Z
            ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) (n + 1) =
            (Module.finrank k
              (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) 0) : ℤ) := by
        intro n
        induction n with
        | zero =>
          rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero]
          simp
        | succ n ih =>
          rw [Scheme.Modules.eulerCharBelow_succ, ih]
          have _ : Subsingleton
              (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) (n + 1)) :=
            hsub (n + 1) (Nat.succ_pos n)
          have hzero : Module.finrank k
              (Cohomology ((𝟙_ Z.Modules) ⊗ (L.zpow ((C * r : ℕ) : ℤ)).obj) (n + 1)) = 0 :=
            Module.finrank_zero_of_subsingleton
          rw [hzero, Nat.cast_zero, mul_zero, add_zero]
      exact hbelow D
    rw [heul]
    have hge := hfinrank_ge r
    have hC_eq : m * K * (d + 1) * r = C * r := rfl
    rw [hC_eq] at hge
    exact_mod_cast hge
  have hcoeff_pos : 0 < (hilbertPoly k d (𝟙_ Z.Modules) L).coeff d :=
    coeff_top_pos_of_pow_le_eval (hilbertPoly k d (𝟙_ Z.Modules) L) d C r₀
      (hilbertPoly_natDegree_le k d (𝟙_ Z.Modules) L) hC_pos hbound
  rw [hilbertPoly_coeff_top] at hcoeff_pos
  have hfac_pos : (0 : ℚ) < (d.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos d
  have hnum_pos : (0 : ℚ) < ((snapperDiff k (List.replicate d L) (𝟙_ Z.Modules) : ℤ) : ℚ) :=
    (div_pos_iff_of_pos_right hfac_pos).mp hcoeff_pos
  exact_mod_cast hnum_pos

end TopAmplePositivity

/-! ### 3. Support Dimension and Positivity of Effective Cartier Divisors -/

section EffectiveCartierPositivity

variable (k : Type u) [Field k]

private lemma nontrivial_unit_stalk (Z : Scheme.{u}) (z : Z) :
    Nontrivial ((𝟙_ Z.Modules).presheaf.stalk z) := by
  let oneTop : Γ(𝟙_ Z.Modules, ⊤) := (1 : Γ(Z, ⊤))
  refine ⟨⟨(𝟙_ Z.Modules).presheaf.germ ⊤ z (Opens.mem_top z) oneTop, 0, fun h0 ↦ ?_⟩⟩
  rw [← map_zero ((𝟙_ Z.Modules).presheaf.germ ⊤ z (Opens.mem_top z)).hom] at h0
  obtain ⟨W, hzW, i, j, hij⟩ := (𝟙_ Z.Modules).presheaf.germ_eq z (Opens.mem_top z)
    (Opens.mem_top z) oneTop 0 h0
  have h10 : (1 : Γ(Z, W)) = (0 : Γ(Z, W)) := by
    have h1 : (𝟙_ Z.Modules).presheaf.map i.op oneTop = (1 : Γ(Z, W)) :=
      map_one (Z.presheaf.map i.op).hom
    have h2 : (𝟙_ Z.Modules).presheaf.map j.op (0 : Γ(𝟙_ Z.Modules, ⊤)) = (0 : Γ(Z, W)) :=
      map_zero (Z.presheaf.map j.op).hom
    exact h1.symm.trans (hij.trans h2)
  have hstalk := congrArg (Z.presheaf.germ W z hzW) h10
  rw [map_one, map_zero] at hstalk
  exact one_ne_zero hstalk

private lemma supportSet_pushforward_subscheme {X : Scheme.{u}} (I : X.IdealSheafData) :
    supportSet ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) =
      (I.support : Set X) := by
  have hunit : supportSet (𝟙_ I.subscheme.Modules) = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    exact nontrivial_unit_stalk I.subscheme z
  rw [supportSet_pushforward_closedImmersion I.subschemeι (𝟙_ I.subscheme.Modules), hunit,
    Set.image_univ, Scheme.IdealSheafData.range_subschemeι]

private lemma mem_zeroLocus_iff_fromSpec_mem_support {X : Scheme.{u}}
    {I : X.IdealSheafData} {U : X.affineOpens} (hU : IsAffineOpen U.1) {a : Γ(X, U)}
    (hIa : I.ideal U = Ideal.span {a}) (q : Spec Γ(X, U)) :
    q ∈ (Spec Γ(X, U)).zeroLocus {(Scheme.ΓSpecIso Γ(X, U)).inv a} ↔
      hU.fromSpec q ∈ (I.support : Set X) := by
  have hqU : hU.fromSpec q ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self q
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hqU, hIa,
    Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff]
  constructor
  · intro hq f hf
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
    intro hmem
    have hmem' : hU.fromSpec q ∈ X.basicOpen a := by
      rw [X.basicOpen_mul] at hmem
      exact hmem.1
    have hmem'' : q ∈ (Spec Γ(X, U)).basicOpen ((Scheme.ΓSpecIso Γ(X, U)).inv a) := by
      rw [← hU.fromSpec_preimage_basicOpen']
      exact hmem'
    exact hq _ rfl hmem''
  · intro hq f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    intro hmem
    rw [← hU.fromSpec_preimage_basicOpen'] at hmem
    exact hq a (Ideal.mem_span_singleton_self a) hmem

private lemma genericPoint_notMem_support_of_isEffectiveCartier {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    genericPoint X ∉ (I.support : Set X) := by
  intro hmem
  obtain ⟨U, hxU, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI
    (genericPoint X)
  let hU : IsAffineOpen U.1 := U.2
  have _ : Nonempty (Spec Γ(X, U)) := ⟨hU.isoSpec.hom ⟨genericPoint X, hxU⟩⟩
  have _ : IsIntegral (Spec Γ(X, U)) := isIntegral_of_isOpenImmersion hU.fromSpec
  let a' : Γ(Spec Γ(X, U), ⊤) := (Scheme.ΓSpecIso Γ(X, U)).inv a
  have ha'0 : a' ≠ 0 := by
    intro h0
    have h0' : a = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1
      (by simpa [a'] using h0)
    have _ : Nontrivial Γ(X, U) := nontrivial_of_nonempty_spec inferInstance
    have h01 : a • (0 : Γ(X, U)) = a • (1 : Γ(X, U)) := by simp [h0']
    exact zero_ne_one (ha h01)
  let g' : Spec Γ(X, U) := hU.primeIdealOf ⟨genericPoint X, hxU⟩
  have hg'_eq : g' = genericPoint (Spec Γ(X, U)) := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion hU.fromSpec,
      hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hg'_zero : genericPoint (Spec Γ(X, U)) ∈ (Spec Γ(X, U)).zeroLocus {a'} := by
    rw [← hg'_eq, mem_zeroLocus_iff_fromSpec_mem_support hU hIa,
      hU.fromSpec_primeIdealOf ⟨genericPoint X, hxU⟩]
    exact hmem
  exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_notMem_zeroLocus ha'0 hg'_zero

/-- Every nontrivial effective Cartier divisor on an integral locally Noetherian scheme of
dimension `d + 1` locally of finite type over `k` has a `d`-dimensional point in its support. -/
theorem exists_topDim_mem_support_effectiveCartier {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hI_ne : I ≠ ⊤) :
    ∃ η ∈ supportSet ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)),
      topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) := by
  rw [supportSet_pushforward_subscheme]
  have hsupp_ne : I.support ≠ ⊥ := fun h ↦ hI_ne ((Scheme.IdealSheafData.support_eq_bot_iff I).mp h)
  obtain ⟨x, hx⟩ : ∃ x : X, x ∈ (I.support : Set X) := by
    by_contra h
    push Not at h
    exact hsupp_ne (SetLike.ext fun z ↦ ⟨fun hz ↦ (h z hz).elim, False.elim⟩)
  obtain ⟨U, hxU, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x
  let hU : IsAffineOpen U.1 := U.2
  have _ : Nonempty (Spec Γ(X, U)) := ⟨hU.isoSpec.hom ⟨x, hxU⟩⟩
  have _ : IsIntegral (Spec Γ(X, U)) := isIntegral_of_isOpenImmersion hU.fromSpec
  have _ : IsLocallyNoetherian (Spec Γ(X, U)) :=
    isLocallyNoetherian_of_isOpenImmersion hU.fromSpec
  let a' : Γ(Spec Γ(X, U), ⊤) := (Scheme.ΓSpecIso Γ(X, U)).inv a
  have ha'0 : a' ≠ 0 := by
    intro h0
    have h0' : a = 0 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1
      (by simpa [a'] using h0)
    have _ : Nontrivial Γ(X, U) := nontrivial_of_nonempty_spec inferInstance
    have h01 : a • (0 : Γ(X, U)) = a • (1 : Γ(X, U)) := by simp [h0']
    exact zero_ne_one (ha h01)
  let x' : Spec Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  have hx'_zero : x' ∈ (Spec Γ(X, U)).zeroLocus {a'} := by
    rw [mem_zeroLocus_iff_fromSpec_mem_support hU hIa, hU.fromSpec_primeIdealOf ⟨x, hxU⟩]
    exact hx
  obtain ⟨y', hy'_max, -⟩ := Scheme.exists_maximal_mem_zeroLocus_specializes hx'_zero
  have hy'_coh : Order.coheight y' = 1 :=
    Scheme.coheight_eq_one_of_maximal_mem_zeroLocus ha'0 hy'_max
  let η : X := hU.fromSpec y'
  have hη_supp : η ∈ (I.support : Set X) :=
    (mem_zeroLocus_iff_fromSpec_mem_support hU hIa y').mp hy'_max.prop
  have hη_coh : Order.coheight η = 1 :=
    (coheight_eq_of_isOpenImmersion hU.fromSpec (x := y')).trans hy'_coh
  have hform := coheight_add_height_eq_topologicalKrullDim k η
  rw [hη_coh, hdim, TauCeti.height_eq_topologicalKrullDim_closure_singleton] at hform
  have hη_dim : topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) := by
    cases hval : topologicalKrullDim (closure ({η} : Set X)) with
    | bot =>
      rw [hval, WithBot.add_bot] at hform
      exact absurd hform WithBot.bot_ne_coe
    | coe e =>
      rw [hval] at hform
      have he' : (1 : ℕ∞) + e = ((d + 1 : ℕ) : ℕ∞) := by exact_mod_cast hform
      have he_eq : e = (d : ℕ∞) := by
        cases e with
        | top =>
          have htop : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by simpa using he'
          exact absurd htop (ENat.top_ne_natCast _)
        | coe m =>
          have hm : 1 + m = d + 1 := by exact_mod_cast he'
          exact_mod_cast (by omega : m = d)
      rw [he_eq]
      rfl
  exact ⟨η, hη_supp, hη_dim⟩

/-- **Support dimension of a nontrivial effective Cartier divisor**: on an integral locally
Noetherian scheme `X` of dimension `d + 1` locally of finite type over `k`, every nontrivial
effective Cartier divisor `I ≠ ⊤` has support dimension `d`. -/
theorem supportDim_effectiveCartier_eq_pred {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hI_ne : I ≠ ⊤) :
    supportDim ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) =
      (d : WithBot ℕ∞) := by
  obtain ⟨η, hη_supp, hη_dim⟩ := exists_topDim_mem_support_effectiveCartier k hdim hI hI_ne
  have hle : (d : WithBot ℕ∞) ≤
      supportDim ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) := by
    rw [← hη_dim]
    have hcl_sub : closure ({η} : Set X) ⊆
        supportSet ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) := by
      rw [supportSet_pushforward_subscheme] at hη_supp ⊢
      exact I.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_supp)
    exact (Topology.IsEmbedding.inclusion hcl_sub).isInducing.topologicalKrullDim_le
  have hlt : supportDim ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) <
      ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hdim]
    change topologicalKrullDim
      (supportSet ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules))) < _
    rw [supportSet_pushforward_subscheme]
    exact topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
      I.support.isClosed (genericPoint_notMem_support_of_isEffectiveCartier hI)
  refine le_antisymm ?_ hle
  cases hval :
      supportDim ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) with
  | bot => exact bot_le
  | coe e =>
    rw [hval] at hlt
    cases e with
    | top =>
      have : (⊤ : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := by exact_mod_cast hlt
      exact (not_lt_of_ge le_top this).elim
    | coe m =>
      have hm : m < d + 1 := by exact_mod_cast hlt
      exact_mod_cast (Nat.le_of_lt_succ hm)

/-- **Strict positivity of a nontrivial effective Cartier divisor against an ample polarization**:
on an integral proper `k`-scheme `X` (`[Infinite k]`) of dimension `d + 1` with ample `H`, every
nontrivial effective Cartier divisor `I ≠ ⊤` satisfies `0 < Δ_{𝒪_X(D), H, …, H}(𝒪_X)`. -/
theorem snapperDiff_effectiveCartier_pos [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hI_ne : I ≠ ⊤) :
    0 < snapperDiff k (hI.divisorLineBundle :: List.replicate d H) (𝟙_ X.Modules) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have _ : IsNoetherian I.subscheme := isNoetherian_of_finiteType I.subschemeι
  have _ : IsLocallyNoetherian I.subscheme := inferInstance
  let M : X.Modules := (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)
  have _ : M.IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι (𝟙_ I.subscheme.Modules)
  have hM_dim : supportDim M = (d : WithBot ℕ∞) :=
    supportDim_effectiveCartier_eq_pred k hdim hI hI_ne
  obtain ⟨η₀, hη₀_supp, hη₀_dim⟩ := exists_topDim_mem_support_effectiveCartier k hdim hI hI_ne
  obtain ⟨T, hT_dim, hT_cov⟩ := exists_finset_topDim_supportSet M d hM_dim.le
  have hη₀_T : η₀ ∈ T := hT_cov η₀ hη₀_supp hη₀_dim
  rw [snapperDiff_cons_eq_subscheme k H hH hI (List.replicate d H)]
  rw [snapperDiff_eq_sum_stalkLength_mul k H hH (List.replicate d H)
    (List.length_replicate) T hT_dim M hM_dim.le hT_cov]
  have hterm_pos (η : X) (hηT : η ∈ T) :
      0 < snapperDiff k
        ((List.replicate d H).map (InvertibleSheaf.pullback (closedPointClosureι η)).obj)
        (𝟙_ (closedPointClosure η).Modules) := by
    rw [List.map_replicate]
    have _ : IsProper (closedPointClosure η ↘ Spec (.of k)) := by
      change IsProper (closedPointClosureι η ≫ (X ↘ Spec (.of k)))
      infer_instance
    have hH_pull : ((InvertibleSheaf.pullback (closedPointClosureι η)).obj H).IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
      exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isClosedImmersion
        (closedPointClosureι η)
    have hZ_dim : topologicalKrullDim (closedPointClosure η) = (d : WithBot ℕ∞) :=
      (topologicalKrullDim_closedPointClosure η).trans (hT_dim η hηT)
    exact snapperDiff_replicate_pos_of_isAmple k hZ_dim _ hH_pull
  have hterm_nonneg (η : X) (hηT : η ∈ T) :
      0 ≤ (stalkLength M η : ℤ) *
        snapperDiff k
          ((List.replicate d H).map (InvertibleSheaf.pullback (closedPointClosureι η)).obj)
          (𝟙_ (closedPointClosure η).Modules) :=
    mul_nonneg (Nat.cast_nonneg _) (hterm_pos η hηT).le
  have hlen_pos : 0 < stalkLength M η₀ := by
    have hnt : Nontrivial (M.presheaf.stalk η₀) := hη₀_supp
    have hfin : Module.length (X.presheaf.stalk η₀) (M.presheaf.stalk η₀) ≠ ⊤ := by
      refine length_stalk_ne_top_of_minimal_support M η₀ fun y hyM hyη₀ ↦ ?_
      by_contra hne
      have hcl_sub : closure ({η₀} : Set X) ⊆ closure ({y} : Set X) :=
        isClosed_closure.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hyη₀))
      have hy_not : y ∉ closure ({η₀} : Set X) := fun hmem ↦
        hne (hyη₀.antisymm (specializes_iff_mem_closure.mpr hmem)).eq
      have hcl_subM : closure ({y} : Set X) ⊆ supportSet M :=
        (isClosed_supportSet M).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyM)
      let Zy := closedPointClosure y
      let iy := closedPointClosureι y
      let Sη : Set Zy := iy.base ⁻¹' closure ({η₀} : Set X)
      have hSη_closed : IsClosed Sη := isClosed_closure.preimage iy.continuous
      have hgen_not : genericPoint Zy ∉ Sη := by
        change iy.base (genericPoint Zy) ∉ closure ({η₀} : Set X)
        rwa [closedPointClosureι_genericPoint y]
      have hSη_dim : topologicalKrullDim Sη = topologicalKrullDim (closure ({η₀} : Set X)) := by
        have hrange : iy.base '' Sη = closure ({η₀} : Set X) := by
          rw [Set.image_preimage_eq_iff]
          have hy_mem : y ∈ Set.range iy.base :=
            ⟨genericPoint Zy, closedPointClosureι_genericPoint y⟩
          have hcl_y : closure ({y} : Set X) ⊆ Set.range iy.base :=
            iy.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
              (Set.singleton_subset_iff.mpr hy_mem)
          exact hcl_sub.trans hcl_y
        let e : Sη ≃ₜ closure ({η₀} : Set X) :=
          ((iy.isClosedEmbedding.isEmbedding.comp
            Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
            (Homeomorph.setCongr (by
              simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
                using hrange))
        exact e.isHomeomorph.topologicalKrullDim_eq
      have _ : LocallyOfFiniteType (Zy ↘ Spec (.of k)) := by
        change LocallyOfFiniteType (iy ≫ (X ↘ Spec (.of k)))
        infer_instance
      have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k) hSη_closed hgen_not
      rw [hSη_dim, topologicalKrullDim_closedPointClosure y, hη₀_dim] at hlt
      have hle : topologicalKrullDim (closure ({y} : Set X)) ≤ (d : WithBot ℕ∞) :=
        ((Topology.IsEmbedding.inclusion hcl_subM).isInducing.topologicalKrullDim_le).trans
          hM_dim.le
      exact not_lt_of_ge hle hlt
    exact (stalkLength_pos_iff_nontrivial_of_ne_top M η₀ hfin).mpr hnt
  have hη₀_pos :
      0 < (stalkLength M η₀ : ℤ) *
        snapperDiff k
          ((List.replicate d H).map (InvertibleSheaf.pullback (closedPointClosureι η₀)).obj)
          (𝟙_ (closedPointClosure η₀).Modules) :=
    mul_pos (Int.natCast_pos.mpr hlen_pos) (hterm_pos η₀ hη₀_T)
  exact lt_of_lt_of_le hη₀_pos (Finset.single_le_sum hterm_nonneg hη₀_T)

end EffectiveCartierPositivity

/-! ### 4. Vanishing and Triviality of Global Sections from Intersection Degree -/

section SectionVanishing

variable (k : Type u) [Field k]

/-- **Negative degree implies no nonzero global sections**: on an integral proper `k`-scheme `X`
(`[Infinite k]`) of dimension `d + 1` with ample `H`, if `Δ_{L, H, …, H}(𝒪_X) < 0`, then
`H⁰(X, L) = 0`. -/
theorem subsingleton_cohomology_zero_of_snapperDiff_lt_zero [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (L : InvertibleSheaf X)
    (hlt : snapperDiff k (L :: List.replicate d H) (𝟙_ X.Modules) < 0) :
    Subsingleton (Cohomology L.obj 0) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have hsub_sec : Subsingleton Γ(L.obj, ⊤) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun s ↦ ?_
    by_contra hs0
    have hreg : L.IsRegularSection s := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hs0
    let I : X.IdealSheafData := L.zeroLocusIdealSheaf s
    have hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
    have hmk : LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk L :=
      hreg.mk_divisorLineBundle_zeroLocusIdealSheaf
    have hlist :
        List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
          (hI.divisorLineBundle :: List.replicate d H) (L :: List.replicate d H) :=
      List.Forall₂.cons hmk (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ rfl⟩)
    have heq := snapperDiff_congr_list k hlist (𝟙_ X.Modules)
    by_cases hItop : I = ⊤
    · have hnv : L.obj.IsNowhereVanishing s := (L.zeroLocusIdealSheaf_eq_top_iff s).mp hItop
      have _ : IsIso (L.obj.unitHomEquivTop.symm s) :=
        (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing L.obj s).mpr hnv
      have htriv : LineBundleClass.mk L = LineBundleClass.mk (InvertibleSheaf.trivial X) :=
        LineBundleClass.mk_eq_mk_iff.mpr
          ⟨(asIso (L.obj.unitHomEquivTop.symm s)).symm ≪≫
            (InvertibleSheaf.trivialObjIsoUnit X).symm⟩
      have hlist' :
          List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
            (L :: List.replicate d H) (InvertibleSheaf.trivial X :: List.replicate d H) :=
        List.Forall₂.cons htriv (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ rfl⟩)
      rw [snapperDiff_congr_list k hlist' (𝟙_ X.Modules), snapperDiff_trivial_left] at hlt
      exact lt_irrefl 0 hlt
    · have hpos := snapperDiff_effectiveCartier_pos k hdim H hH hI hItop
      rw [heq] at hpos
      linarith
  exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X L.obj).toEquiv.subsingleton

/-- **Degree zero with a nonzero global section implies triviality**: on an integral proper
`k`-scheme `X` (`[Infinite k]`) of dimension `d + 1` with ample `H`, if
`Δ_{L, H, …, H}(𝒪_X) = 0` and `L` has a nonzero global section, then `L ≅ 𝒪_X`. -/
theorem nonempty_iso_unit_of_ne_zero_of_snapperDiff_eq_zero [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (L : InvertibleSheaf X)
    (heq0 : snapperDiff k (L :: List.replicate d H) (𝟙_ X.Modules) = 0)
    {s : Γ(L.obj, ⊤)} (hs0 : s ≠ 0) :
    Nonempty (L.obj ≅ 𝟙_ X.Modules) := by
  have hreg : L.IsRegularSection s := InvertibleSheaf.isRegularSection_iff_ne_zero.mpr hs0
  let I : X.IdealSheafData := L.zeroLocusIdealSheaf s
  have hI : I.IsEffectiveCartier := hreg.isEffectiveCartier_zeroLocusIdealSheaf
  have hmk : LineBundleClass.mk hI.divisorLineBundle = LineBundleClass.mk L :=
    hreg.mk_divisorLineBundle_zeroLocusIdealSheaf
  have hlist :
      List.Forall₂ (fun A B ↦ LineBundleClass.mk A = LineBundleClass.mk B)
        (hI.divisorLineBundle :: List.replicate d H) (L :: List.replicate d H) :=
    List.Forall₂.cons hmk (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ rfl⟩)
  have hItop : I = ⊤ := by
    by_contra hne
    have hpos := snapperDiff_effectiveCartier_pos k hdim H hH hI hne
    rw [snapperDiff_congr_list k hlist (𝟙_ X.Modules), heq0] at hpos
    exact lt_irrefl 0 hpos
  have hnv : L.obj.IsNowhereVanishing s := (L.zeroLocusIdealSheaf_eq_top_iff s).mp hItop
  have _ : IsIso (L.obj.unitHomEquivTop.symm s) :=
    (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing L.obj s).mpr hnv
  exact ⟨(asIso (L.obj.unitHomEquivTop.symm s)).symm⟩

/-- **Degree zero implies `h⁰(X, L) ≤ 1` over an algebraically closed field**: on an integral
proper `k`-scheme `X` (`[IsAlgClosed k]`) of dimension `d + 1` with ample `H`, if
`Δ_{L, H, …, H}(𝒪_X) = 0`, then `dim_k H⁰(X, L) ≤ 1`. -/
theorem finrank_cohomology_zero_le_one_of_snapperDiff_eq_zero [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    {d : ℕ} (hdim : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (H : InvertibleSheaf X) (hH : H.IsAmple) (L : InvertibleSheaf X)
    (heq0 : snapperDiff k (L :: List.replicate d H) (𝟙_ X.Modules) = 0) :
    Module.finrank k (Cohomology L.obj 0) ≤ 1 := by
  by_cases h0 : ∀ s : Γ(L.obj, ⊤), s = 0
  · have _ : Subsingleton Γ(L.obj, ⊤) := subsingleton_iff_forall_eq 0 |>.mpr h0
    rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k,
      Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1
  · push Not at h0
    obtain ⟨s, hs0⟩ := h0
    obtain ⟨e⟩ := nonempty_iso_unit_of_ne_zero_of_snapperDiff_eq_zero k hdim H hH L heq0 hs0
    rw [Scheme.Modules.finrank_cohomology_congr k e 0,
      Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k]
    have hbij : Function.Bijective (X ↘ Spec (.of k)).appTop :=
      X.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k
    have hbase : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X) := by
      have hcomp : Scheme.Modules.baseRingToGlobalSections k X =
          (X ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
        ext c
        exact Scheme.Modules.baseRingToGlobalSections_apply k X c
      rw [hcomp]
      exact hbij.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)
    let eLin : k ≃ₗ[k] Γ(𝟙_ X.Modules, ⊤) :=
      { toFun := fun c ↦ (Scheme.Modules.baseRingToGlobalSections k X c : Γ(X, ⊤))
        invFun := Function.surjInv hbase.2
        left_inv := Function.leftInverse_surjInv hbase
        right_inv := Function.rightInverse_surjInv hbase.2
        map_add' := fun a b ↦ map_add (Scheme.Modules.baseRingToGlobalSections k X) a b
        map_smul' := fun a b ↦ by
          change Scheme.Modules.baseRingToGlobalSections k X (a * b) =
            Scheme.Modules.baseRingToGlobalSections k X a *
              Scheme.Modules.baseRingToGlobalSections k X b
          exact map_mul (Scheme.Modules.baseRingToGlobalSections k X) a b }
    rw [← eLin.finrank_eq, Module.finrank_self]

end SectionVanishing

end AlgebraicGeometry

end
