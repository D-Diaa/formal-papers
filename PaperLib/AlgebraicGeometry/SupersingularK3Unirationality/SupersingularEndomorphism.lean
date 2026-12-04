module

public import PaperLib.AlgebraicGeometry.SupersingularK3Unirationality.HasseInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Noncommutativity and Rank Four of Supersingular Endomorphism Algebras

Over an algebraically closed field `k` of odd prime characteristic `p`, this module proves:
1. **Deuring's noncommutativity theorem**: via Vélu isogenies of large prime degree `ℓ`,
   the pigeonhole principle over the roots of `hassePoly p`, `natCard_autGroup_dvd_twenty_four`,
   and an elementary 2-dimensional kernel argument on `E[ℓ]`, the endomorphism ring `End_k(E)`
   of any supersingular elliptic curve `E` is noncommutative.
2. **Rank four**: orthogonalization for the positive definite degree quadratic form on any
   noncommutative endomorphism ring `Hom W W` produces a `ℚ`-basis `{1, i, j, ij}` of
   `ℚ ⊗[ℤ] Hom W W`, hence `Module.finrank ℚ (ℚ ⊗[ℤ] Hom W W) = 4`.

## Main results

- `AlgebraicGeometry.SupersingularK3.exists_supersingular_legendre_finrank_end_eq_four`:
  over any algebraically closed field `k` of odd prime characteristic `p`, there exists a
  supersingular Legendre curve `E_λ = freyCurve 1 (-λ)` (`λ ≠ 0, 1`) with
  `Module.finrank ℚ (ℚ ⊗[ℤ] Hom E_λ E_λ) = 4`.
-/

@[expose] public section

universe u

open WeierstrassCurve TauCeti TauCeti.Isogeny
open scoped TensorProduct

namespace AlgebraicGeometry.SupersingularK3

/-! ### 1. Noncommutativity of the Endomorphism Ring of a Supersingular Curve -/

section Noncommutativity

/-- Scalar multiplication by a nonzero integer on `Hom W W` is injective. -/
private theorem hom_zsmul_right_injective {F : Type*} [Field F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    Function.Injective (fun x : Hom W W ↦ n • x) := by
  intro x y hxy
  have h1 : (n : Hom W W) * x = (n : Hom W W) * y := by
    simpa [zsmul_eq_mul] using hxy
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hn) h1

/-- A 6-line linear algebra lemma: three nonzero endomorphisms `T₁, T₂, T₃` of a 2-dimensional
vector space `V` over a field `F` whose kernels are three distinct 1-dimensional subspaces cannot
pairwise commute. -/
private theorem not_pairwise_commute_of_three_distinct_kernels
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 2) F V)
    (T₁ T₂ T₃ : V →ₗ[F] V)
    (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (h3 : T₃ ≠ 0)
    (v₁ v₂ v₃ : V) (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (hv3 : v₃ ≠ 0)
    (hk1 : T₁ v₁ = 0) (hk2 : T₂ v₂ = 0) (hk3 : T₃ v₃ = 0)
    (h12 : ∀ a : F, v₂ ≠ a • v₁)
    (h13 : ∀ a : F, v₃ ≠ a • v₁)
    (h23 : ∀ a : F, v₃ ≠ a • v₂)
    (hc12 : T₁.comp T₂ = T₂.comp T₁)
    (hc13 : T₁.comp T₃ = T₃.comp T₁) : False := by
  let _ : Module.Finite F V := Module.Finite.of_basis b
  -- Any nonzero `T` with `T v = 0` (`v ≠ 0`) has `ker T = span F {v}` since `dim V = 2`.
  have hker_eq : ∀ (T : V →ₗ[F] V) (v : V), T ≠ 0 → v ≠ 0 → T v = 0 →
      ∀ w : V, T w = 0 → ∃ a : F, w = a • v := by
    intro T v hT hv hTv w hTw
    by_contra hnot
    have hli : LinearIndependent F ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • v + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra hg1
        apply hnot
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have : g 1 • w = -(g 0 • v) := eq_neg_of_add_eq_zero_right h0
        calc w = (g 1)⁻¹ • (g 1 • w) := by rw [inv_smul_smul₀ hg1]
          _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [this]
          _ = (-(g 1)⁻¹ * g 0) • v := by rw [smul_neg, smul_smul]; ring_nf; rw [neg_smul]
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at h0
        exact (smul_eq_zero.mp h0).resolve_right hv
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have hspan : Submodule.span F (Set.range ![v, w]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Module.finrank_eq_card_basis b]
    apply hT
    ext x
    have hx : x ∈ Submodule.span F (Set.range ![v, w]) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    simp [Fin.sum_univ_two, hTv, hTw]
  -- `T₁` preserves `ker T₂ = F v₂` and `ker T₃ = F v₃`.
  have hT1_v2 : ∃ lam₂ : F, T₁ v₂ = lam₂ • v₂ := by
    apply hker_eq T₂ v₂ h2 hv2 hk2 (T₁ v₂)
    have := LinearMap.congr_fun hc12 v₂
    simpa [hk2] using this.symm
  have hT1_v3 : ∃ lam₃ : F, T₁ v₃ = lam₃ • v₃ := by
    apply hker_eq T₃ v₃ h3 hv3 hk3 (T₁ v₃)
    have := LinearMap.congr_fun hc13 v₃
    simpa [hk3] using this.symm
  obtain ⟨lam₂, hlam₂⟩ := hT1_v2
  obtain ⟨lam₃, hlam₃⟩ := hT1_v3
  have hlam3_ne : lam₃ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hlam₃
    obtain ⟨a, ha⟩ := hker_eq T₁ v₁ h1 hv1 hk1 v₃ hlam₃
    exact h13 a ha
  -- `{v₁, v₂}` is a basis of `V`, so `v₃ = c 0 • v₁ + c 1 • v₂` with `c 0 ≠ 0`.
  have hli12 : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • v₁ + g 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hg1
      apply h12 (-(g 1)⁻¹ * g 0)
      have : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right h0
      calc v₂ = (g 1)⁻¹ • (g 1 • v₂) := by rw [inv_smul_smul₀ hg1]
        _ = (g 1)⁻¹ • (-(g 0 • v₁)) := by rw [this]
        _ = (-(g 1)⁻¹ * g 0) • v₁ := by rw [smul_neg, smul_smul]; ring_nf; rw [neg_smul]
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv1
    intro i; fin_cases i <;> assumption
  have hspan12 : Submodule.span F (Set.range ![v₁, v₂]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli12, Module.finrank_eq_card_basis b]
  have hv3_mem : v₃ ∈ Submodule.span F (Set.range ![v₁, v₂]) := by rw [hspan12]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv3_mem
  obtain ⟨c, hc⟩ := hv3_mem
  have hv3_eq : v₃ = c 0 • v₁ + c 1 • v₂ := by simpa [Fin.sum_univ_two] using hc.symm
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hv3_eq
    exact h23 (c 1) hv3_eq
  -- Apply `T₁` to `v₃ = c 0 • v₁ + c 1 • v₂` and equate coefficients of `v₁`.
  have hcomb : (lam₃ * c 0) • v₁ + (lam₃ * c 1 - c 1 * lam₂) • v₂ = 0 := by
    have hL : T₁ v₃ = (c 1 * lam₂) • v₂ := by
      rw [hv3_eq, map_add, map_smul, map_smul, hk1, smul_zero, zero_add, hlam₂, smul_smul]
    have hR : T₁ v₃ = (lam₃ * c 0) • v₁ + (lam₃ * c 1) • v₂ := by
      rw [hlam₃, hv3_eq, smul_add, smul_smul, smul_smul]
    have hsub : (lam₃ * c 0) • v₁ + (lam₃ * c 1) • v₂ - (c 1 * lam₂) • v₂ = 0 := by
      rw [← hR, ← hL, sub_self]
    rw [add_sub_assoc, ← sub_smul] at hsub
    exact hsub
  have hcoeff := Fintype.linearIndependent_iff.mp hli12 ![lam₃ * c 0, lam₃ * c 1 - c 1 * lam₂]
    (by simpa [Fin.sum_univ_two] using hcomb) 0
  exact mul_ne_zero hlam3_ne hc0_ne hcoeff

/-- If `E` is supersingular over an algebraically closed field `k` of characteristic `p`,
and `Φ ≤ E[ℓ]` is a finite subgroup of prime order `ℓ ≠ p`, then the Vélu quotient `E / Φ` is
also supersingular. -/
private theorem isSupersingular_veluCurve_of_prime_order
    {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p : ℕ) [hp : Fact p.Prime]
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (Φ : AddSubgroup (W.toAffine⁄k).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, ℓ • P = 0) :
    (WeierstrassCurve.Affine.veluCurve W.toAffine Φ).IsSupersingular p := by
  let W' := WeierstrassCurve.Affine.veluCurve W.toAffine Φ
  let ψ := WeierstrassCurve.Affine.veluIsogeny W.toAffine Φ
  have _ : W'.IsElliptic := WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine Φ
  rw [WeierstrassCurve.isSupersingular_iff_of_isAlgClosed k,
    show (W'.baseChange k).toAffine = W'.toAffine from WeierstrassCurve.Affine.baseChange_self _]
  rw [WeierstrassCurve.isSupersingular_iff_of_isAlgClosed k,
    show (W.baseChange k).toAffine = W.toAffine from WeierstrassCurve.Affine.baseChange_self _]
    at hss
  rw [AddSubgroup.eq_bot_iff_forall]
  intro Q hQ
  rw [AddSubgroup.torsionBy.nsmul_iff] at hQ
  obtain ⟨P, rfl⟩ := TauCeti.Isogeny.Hom.pointMap_surjective (Hom.ofIsogeny_ne_zero ψ) Q
  let eSelf := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine
  have hker_ψ : ψ.ker = Φ := WeierstrassCurve.Affine.ker_veluIsogeny W.toAffine Φ
  have hpP : eSelf (p • P) ∈ Φ := by
    rw [← hker_ψ, TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero,
      ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, TauCeti.Isogeny.Hom.pointMap_nsmul]
    exact hQ
  have hℓpP : p • (ℓ • P) = 0 := by
    rw [smul_comm]
    exact eSelf.injective (by rw [map_nsmul, map_zero]; exact hΦ _ hpP)
  have hℓP : ℓ • P = 0 := by
    have hmem : ℓ • P ∈ AddSubgroup.torsionBy W.toAffine.Point p :=
      AddSubgroup.torsionBy.nsmul_iff.mpr hℓpP
    rwa [hss, AddSubgroup.mem_bot] at hmem
  have hcop : Nat.Coprime p ℓ := (hp.out.coprime_iff_not_dvd).mpr fun hdvd ↦
    hℓp ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp hdvd).symm
  have hPmem : eSelf P ∈ Φ := by
    have hbez := Nat.gcd_eq_gcd_ab p ℓ
    rw [hcop.gcd_eq_one] at hbez
    push_cast at hbez
    have hPeq : P = (Nat.gcdA p ℓ) • (p • P) + (Nat.gcdB p ℓ) • (ℓ • P) := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
      have : (Nat.gcdA p ℓ * (p : ℤ) + Nat.gcdB p ℓ * (ℓ : ℤ)) = 1 := by linarith
      rw [this, one_zsmul]
    rw [hℓP, smul_zero, add_zero] at hPeq
    rw [hPeq, map_zsmul]
    exact Φ.zsmul_mem hpP _
  have hPker : eSelf P ∈ ψ.ker := by rwa [hker_ψ]
  exact (TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ P).trans
    ((TauCeti.Isogeny.mem_ker_iff_toPointHom_eq_zero ψ P).mp hPker)

/-- **Deuring's noncommutativity theorem**: over an algebraically closed field `k` of odd prime
characteristic `p`, the endomorphism ring `Hom W.toAffine W.toAffine` of any supersingular
elliptic curve `W` is noncommutative. -/
theorem not_comm_hom_of_isSupersingular
    {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) [CharP k p]
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p) :
    ∃ f g : Hom W.toAffine W.toAffine, f * g ≠ g * f := by
  classical
  -- Set of Hasse polynomial roots in `k`.
  set S : Finset k := (hassePoly p (k := k)).roots.toFinset
  -- Pick a prime `ℓ > max p (27 * S.card)`.
  obtain ⟨ℓ, hℓgt, hℓprime⟩ := Nat.exists_infinite_primes (max p (27 * S.card) + 1)
  have hℓp : ℓ ≠ p := by
    have : p < ℓ := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hℓgt)
    exact this.ne'
  have hℓbig : 27 * S.card < ℓ + 1 := by
    have : 27 * S.card < ℓ := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hℓgt)
    omega
  let _ : Fact ℓ.Prime := ⟨hℓprime⟩
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff k p ℓ).mp h0
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp.out hℓprime).mp hdvd).symm
  -- Basis `{e₀, e₁}` of `E[ℓ]` over `ZMod ℓ`.
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy ℓ hℓk
  set V := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
  -- Index `ℓ + 1` lines in `V` by `Option (ZMod ℓ)`: `none ↦ b 0`, `some a ↦ a • b 0 + b 1`.
  let vec : Option (ZMod ℓ) → V
    | none => b 0
    | some a => a • b 0 + b 1
  have hvec_ne : ∀ r, vec r ≠ 0 := by
    intro r hr
    cases r with
    | none => exact b.ne_zero 0 hr
    | some a =>
      have := congrArg (b.repr · 1) hr
      simp [vec] at this
  have hvec_not_smul : ∀ r s, r ≠ s → ∀ c : ZMod ℓ, vec s ≠ c • vec r := by
    intro r s hrs c heq
    cases r with
    | none =>
      cases s with
      | none => exact hrs rfl
      | some a =>
        have := congrArg (b.repr · 1) heq
        simp [vec] at this
    | some a =>
      cases s with
      | none =>
        have h1 := congrArg (b.repr · 1) heq
        simp [vec] at h1
        have hc0 : c = 0 := h1.symm
        rw [hc0, zero_smul] at heq
        exact hvec_ne none heq
      | some a' =>
        have h1 := congrArg (b.repr · 1) heq
        simp [vec] at h1
        have h0 := congrArg (b.repr · 0) heq
        simp [vec, ← h1] at h0
        exact hrs (congrArg some h0.symm)
  -- Identify `(W.toAffine⁄k).toAffine.Point` with `W.toAffine.Point` via `equivBaseChangeSelf`.
  let eSelf : W.toAffine.Point ≃+ (W.toAffine⁄k).toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivBaseChangeSelf W.toAffine
  let lineSub (r : Option (ZMod ℓ)) : AddSubgroup (W.toAffine⁄k).toAffine.Point :=
    AddSubgroup.zmultiples (eSelf (vec r : W.toAffine.Point))
  have hvec_tors : ∀ r, ℓ • (vec r : W.toAffine.Point) = 0 := fun r ↦
    AddSubgroup.torsionBy.nsmul_iff.mp (vec r).2
  have hline_card : ∀ r, Nat.card (lineSub r) = ℓ := by
    intro r
    have hord : addOrderOf (eSelf (vec r : W.toAffine.Point)) = ℓ := by
      have hℓ0 : ℓ • eSelf (vec r : W.toAffine.Point) = 0 := by
        rw [← map_nsmul, hvec_tors r, map_zero]
      have hdvd : addOrderOf (eSelf (vec r : W.toAffine.Point)) ∣ ℓ :=
        addOrderOf_dvd_of_nsmul_eq_zero hℓ0
      refine (hℓprime.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ ?_
      have hv0 : eSelf (vec r : W.toAffine.Point) = 0 :=
        AddMonoid.addOrderOf_eq_one_iff.mp h1
      exact hvec_ne r (Subtype.ext (eSelf.injective (hv0.trans (map_zero eSelf).symm)))
    rw [Nat.card_zmultiples, hord]
  have hline_fin : ∀ r, Finite (lineSub r) := fun r ↦
    Nat.finite_of_card_ne_zero (by rw [hline_card r]; exact hℓprime.ne_zero)
  have hline_tors : ∀ r, ∀ P ∈ lineSub r, ℓ • P = 0 := by
    intro r P hP
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
    rw [smul_comm, ← map_nsmul, hvec_tors r, map_zero, smul_zero]
  -- Construct Vélu isogenies `ψ r : W → W_r` and classify each `W_r` as `freyCurve 1 (-l_r)`.
  have hvelu_ss : ∀ r,
      (WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r)).IsSupersingular p :=
    fun r ↦ by
      have _ := hline_fin r
      exact isSupersingular_veluCurve_of_prime_order p W hss ℓ hℓprime hℓp (lineSub r)
        (hline_tors r)
  have hclass : ∀ r, ∃ (C : VariableChange k) (l : k),
      l ∈ S ∧
        C • WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r) = freyCurve (1 : k) (-l) := by
    intro r
    have _ := hline_fin r
    have _ := WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine (lineSub r)
    obtain ⟨C, l, hl, hC⟩ :=
      exists_variableChange_eq_freyCurve_root_hassePoly p hp2 _ (hvelu_ss r)
    exact ⟨C, l, Multiset.mem_toFinset.mpr hl, hC⟩
  choose C_of l_of hl_mem hC_eq using hclass
  -- Pigeonhole: `Finset.univ : Finset (Option (ZMod ℓ))` has card `ℓ + 1 > 27 * S.card`.
  have hcard_univ : (Finset.univ : Finset (Option (ZMod ℓ))).card = ℓ + 1 := by
    simp [Fintype.card_option, ZMod.card]
  have hpig : S.card * 27 < (Finset.univ : Finset (Option (ZMod ℓ))).card := by
    rw [hcard_univ]; omega
  obtain ⟨l₀, hl₀S, hfib_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ) (t := S) (f := l_of)
      (fun r _ ↦ hl_mem r) hpig
  set fib := Finset.univ.filter (fun r : Option (ZMod ℓ) ↦ l_of r = l₀)
  have hfib_nonempty : fib.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀⟩ := hfib_nonempty
  have hl₀_eq : l_of r₀ = l₀ := (Finset.mem_filter.mp hr₀).2
  -- For each `r ∈ fib`, construct `α r : Isogeny W W` of degree `ℓ^2` with `lineSub r ≤ ker (α r)`.
  have hψ_ell : ∀ r, (WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r)).IsElliptic := by
    intro r
    have _ := hline_fin r
    exact WeierstrassCurve.Affine.isElliptic_veluCurve W.toAffine (lineSub r)
  let ψ : ∀ r,
      Isogeny W.toAffine (WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r)).toAffine :=
    fun r ↦ let _ := hline_fin r; WeierstrassCurve.Affine.veluIsogeny W.toAffine (lineSub r)
  have hdeg_ψ : ∀ r, (ψ r).degree = ℓ := fun r ↦ by
    let _ := hline_fin r
    change (WeierstrassCurve.Affine.veluIsogeny W.toAffine (lineSub r)).degree = ℓ
    rw [WeierstrassCurve.Affine.degree_veluIsogeny, hline_card r]
  have hker_ψ : ∀ r, (ψ r).ker = lineSub r := fun r ↦ by
    let _ := hline_fin r
    change (WeierstrassCurve.Affine.veluIsogeny W.toAffine (lineSub r)).ker = lineSub r
    exact WeierstrassCurve.Affine.ker_veluIsogeny W.toAffine (lineSub r)
  -- For `r ∈ fib`, `C_of r₀⁻¹ * C_of r` carries `W_r` to `W_{r₀}`.
  have hiso_eq : ∀ r ∈ fib,
      ((C_of r₀)⁻¹ * C_of r) • (WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r)).toAffine =
        (WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r₀)).toAffine := by
    intro r hr
    have hlr : l_of r = l_of r₀ := (Finset.mem_filter.mp hr).2.trans hl₀_eq.symm
    have hfull :
        ((C_of r₀)⁻¹ * C_of r) • WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r) =
          WeierstrassCurve.Affine.veluCurve W.toAffine (lineSub r₀) := by
      rw [mul_smul, hC_eq r, hlr, ← hC_eq r₀, inv_smul_smul]
    exact congrArg WeierstrassCurve.toAffine hfull
  let α (r : Option (ZMod ℓ)) (hr : r ∈ fib) : Isogeny W.toAffine W.toAffine :=
    (let _ := hψ_ell r₀; (ψ r₀).dual).comp
      ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of r) (hiso_eq r hr)).comp (ψ r))
  have hdeg_α : ∀ r (hr : r ∈ fib), (α r hr).degree = ℓ ^ 2 := by
    intro r hr
    let _ := hψ_ell r₀
    dsimp [α]
    rw [degree_comp, degree_comp, degree_dual, degree_variableChangeIsogeny, one_mul,
      hdeg_ψ r₀, hdeg_ψ r, sq]
  -- Count how many `r ∈ fib` have `torsionLinearMap (Hom.ofIsogeny (α r hr)) ℓ = 0`.
  set bad := fib.filter (fun r ↦
    if hr : r ∈ fib then (Hom.ofIsogeny (α r hr)).torsionLinearMap ℓ = 0 else False)
  have hbad_le24 : bad.card ≤ 24 := by
    have hℓ_ne0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓprime.ne_zero
    set mℓ : Isogeny W.toAffine W.toAffine := mulByIntIsogenyOfNeZero W.toAffine hℓ_ne0
    have hmℓ_ker : mℓ.ker = V.map eSelf.toAddMonoidHom := by
      have hker0 := ker_mulByIntIsogeny_eq_torsionBy (W := W.toAffine) (n := (ℓ : ℤ))
        (psiFunctionField_ne_zero_of_Δ_ne_zero W.toAffine W.isUnit_Δ.ne_zero hℓ_ne0)
      ext P
      change P ∈ mℓ.ker ↔ P ∈ V.map eSelf.toAddMonoidHom
      rw [hker0]
      constructor
      · intro hP
        refine ⟨eSelf.symm P, ?_, eSelf.apply_symm_apply P⟩
        change (ℓ : ℤ) • eSelf.symm P = 0
        rw [← map_zsmul, show (ℓ : ℤ) • P = 0 from hP, map_zero]
      · rintro ⟨Q, hQ, rfl⟩
        change (ℓ : ℤ) • eSelf Q = 0
        rw [← map_zsmul, show (ℓ : ℤ) • Q = 0 from hQ, map_zero]
    have hmℓ_card : Nat.card mℓ.ker = mℓ.degree := by
      rw [hmℓ_ker, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, sq]
      have hcard_map : Nat.card (V.map eSelf.toAddMonoidHom) = Nat.card V :=
        Nat.card_congr
          (AddSubgroup.equivMapOfInjective V eSelf.toAddMonoidHom eSelf.injective).toEquiv.symm
      rw [hcard_map]
      have e : V ≃ (Fin 2 → ZMod ℓ) := b.equivFun.toEquiv
      rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.card_zmod, sq]
    have hfactor : ∀ r (hr : r ∈ bad), ∃ u : (Hom W.toAffine W.toAffine)ˣ,
        Hom.ofIsogeny (α r (Finset.mem_of_mem_filter r hr)) = (u : Hom W.toAffine W.toAffine) *
          Hom.ofIsogeny mℓ := by
      intro r hr
      have hrfib : r ∈ fib := Finset.mem_of_mem_filter r hr
      have hT0 : (Hom.ofIsogeny (α r hrfib)).torsionLinearMap ℓ = 0 := by
        have hmem := (Finset.mem_filter.mp hr).2
        simp only [hrfib, ↓reduceDIte] at hmem
        exact hmem
      have hsep_α : Algebra.IsSeparable (α r hrfib).fieldPullback.fieldRange
          W.toAffine.FunctionField :=
        ((α r hrfib).isSeparable_dual_and_self_iff.mpr
          (by rw [hdeg_α r hrfib, Nat.cast_pow]; exact pow_ne_zero 2 hℓk)).2
      have hle : mℓ.ker ≤ (α r hrfib).ker := by
        intro P hP
        rw [hmℓ_ker] at hP
        obtain ⟨Q, hQ, rfl⟩ := hP
        have h0 := LinearMap.congr_fun hT0 ⟨Q, hQ⟩
        have h0' := congrArg Subtype.val h0
        simp only [Hom.torsionLinearMap_apply, LinearMap.zero_apply,
          ZeroMemClass.coe_zero] at h0'
        rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at h0'
        exact (mem_ker_iff_toPointHom_eq_zero (α r hrfib) Q).mpr h0'
      obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_ker_le hmℓ_card (α r hrfib)).mpr hle
      have hdegχ : χ.degree = 1 := by
        have hd := congrArg Isogeny.degree hχ
        rw [degree_comp, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, hdeg_α r hrfib] at hd
        exact (Nat.mul_eq_right (pow_ne_zero 2 hℓprime.ne_zero)).mp hd
      obtain ⟨χ', h1, h2⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one χ hdegχ
      refine ⟨⟨Hom.ofIsogeny χ, Hom.ofIsogeny χ',
        by
          change (Hom.ofIsogeny χ).comp (Hom.ofIsogeny χ') = Hom.id _
          rw [Hom.ofIsogeny_comp_ofIsogeny, h2, ← Hom.id_def],
        by
          change (Hom.ofIsogeny χ').comp (Hom.ofIsogeny χ) = Hom.id _
          rw [Hom.ofIsogeny_comp_ofIsogeny, h1, ← Hom.id_def]⟩, ?_⟩
      change Hom.ofIsogeny (α r hrfib) = (Hom.ofIsogeny χ).comp (Hom.ofIsogeny mℓ)
      rw [Hom.ofIsogeny_comp_ofIsogeny, hχ]
    -- The map `r ↦ u_r` from `bad` to `(Hom W W)ˣ` is injective.
    choose u_of hu_eq using fun x : bad ↦ hfactor x.1 x.2
    have hu_inj : Function.Injective u_of := by
      intro x y hxy
      apply Subtype.ext
      have hα_eq : Hom.ofIsogeny (α x.1 (Finset.mem_of_mem_filter x.1 x.2)) =
          Hom.ofIsogeny (α y.1 (Finset.mem_of_mem_filter y.1 y.2)) := by
        rw [hu_eq x, hu_eq y, hxy]
      let _ := hψ_ell r₀
      set D := (ψ r₀).dual
      have hcancel : (variableChangeIsogeny ((C_of r₀)⁻¹ * C_of x.1)
          (hiso_eq x.1 (Finset.mem_of_mem_filter x.1 x.2))).comp (ψ x.1) =
          (variableChangeIsogeny ((C_of r₀)⁻¹ * C_of y.1)
          (hiso_eq y.1 (Finset.mem_of_mem_filter y.1 y.2))).comp (ψ y.1) := by
        have hcomp : (Hom.ofIsogeny D).comp (Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of x.1)
              (hiso_eq x.1 (Finset.mem_of_mem_filter x.1 x.2))).comp (ψ x.1))) =
            (Hom.ofIsogeny D).comp (Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of y.1)
              (hiso_eq y.1 (Finset.mem_of_mem_filter y.1 y.2))).comp (ψ y.1))) := by
          simpa [α, Hom.ofIsogeny_comp_ofIsogeny] using hα_eq
        have hcomp2 : (Hom.ofIsogeny (ψ r₀)).comp (Hom.ofIsogeny D) =
            ((ℓ : ℤ) • Hom.id _) := by
          rw [ofIsogeny_comp_ofIsogeny_dual, hdeg_ψ r₀, natCast_zsmul]
        have hsmul : (ℓ : ℤ) • Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of x.1)
              (hiso_eq x.1 (Finset.mem_of_mem_filter x.1 x.2))).comp (ψ x.1)) =
            (ℓ : ℤ) • Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of y.1)
              (hiso_eq y.1 (Finset.mem_of_mem_filter y.1 y.2))).comp (ψ y.1)) := by
          have hstep := congrArg (fun f ↦ (Hom.ofIsogeny (ψ r₀)).comp f) hcomp
          rw [← Hom.comp_assoc, ← Hom.comp_assoc, hcomp2, Hom.zsmul_comp, Hom.zsmul_comp,
            Hom.id_comp, Hom.id_comp] at hstep
          exact hstep
        have hdiff0 : (ℓ : ℤ) • (Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of x.1)
              (hiso_eq x.1 (Finset.mem_of_mem_filter x.1 x.2))).comp (ψ x.1)) -
            Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of y.1)
              (hiso_eq y.1 (Finset.mem_of_mem_filter y.1 y.2))).comp (ψ y.1))) = 0 := by
          rw [smul_sub, hsmul, sub_self]
        have hdeg0 : (Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of x.1)
              (hiso_eq x.1 (Finset.mem_of_mem_filter x.1 x.2))).comp (ψ x.1)) -
            Hom.ofIsogeny
            ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of y.1)
              (hiso_eq y.1 (Finset.mem_of_mem_filter y.1 y.2))).comp (ψ y.1))).degree = 0 := by
          have h := congrArg Hom.degree hdiff0
          rw [Hom.degree_zsmul, Hom.degree_zero, Int.natAbs_natCast] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hℓprime.ne_zero)
        exact Hom.ofIsogeny_injective (sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).mp hdeg0))
      -- Equal isogenies have equal kernels, and `variableChangeIsogeny` has trivial kernel.
      have hker_vc : ∀ (r : Option (ZMod ℓ)) (hr : r ∈ fib),
          ((variableChangeIsogeny ((C_of r₀)⁻¹ * C_of r) (hiso_eq r hr)).comp (ψ r)).ker =
            lineSub r := by
        intro r hr
        let _ := hψ_ell r
        set g := variableChangeIsogeny ((C_of r₀)⁻¹ * C_of r) (hiso_eq r hr)
        have hsep_gψ : Algebra.IsSeparable (g.comp (ψ r)).fieldPullback.fieldRange
            W.toAffine.FunctionField := by
          refine ((g.comp (ψ r)).isSeparable_dual_and_self_iff.mpr ?_).2
          rw [degree_comp, degree_variableChangeIsogeny, hdeg_ψ r, one_mul]
          exact hℓk
        have hbij : Function.Injective (Hom.ofIsogeny g).pointMap := by
          intro a b hab
          have hdeg1 := degree_variableChangeIsogeny ((C_of r₀)⁻¹ * C_of r) (hiso_eq r hr)
          obtain ⟨χ, h1, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one g hdeg1
          have hstep := congrArg (Hom.ofIsogeny χ).pointMap hab
          rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, h1,
            ← Hom.id_def, Hom.id_pointMap, Hom.id_pointMap] at hstep
          exact hstep
        ext P
        obtain ⟨Q, rfl⟩ := eSelf.surjective P
        have hmem_iff : eSelf Q ∈ (g.comp (ψ r)).ker ↔ eSelf Q ∈ (ψ r).ker := by
          rw [mem_ker_iff_toPointHom_eq_zero (g.comp (ψ r)) Q,
            mem_ker_iff_toPointHom_eq_zero (ψ r) Q,
            ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
            ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
          exact ⟨fun h ↦ hbij (h.trans (Hom.pointMap_zero (Hom.ofIsogeny g)).symm),
            fun h ↦ by rw [h, Hom.pointMap_zero]⟩
        exact hmem_iff.trans (by rw [hker_ψ r])
      have hker_eq : lineSub x.1 = lineSub y.1 := by
        rw [← hker_vc x.1 (Finset.mem_of_mem_filter x.1 x.2), hcancel,
          hker_vc y.1 (Finset.mem_of_mem_filter y.1 y.2)]
      by_contra hne
      have hmem : eSelf (vec y.1 : W.toAffine.Point) ∈ lineSub x.1 := by
        rw [hker_eq]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have hm' : m • (vec x.1 : W.toAffine.Point) = (vec y.1 : W.toAffine.Point) :=
        eSelf.injective (by simpa [map_zsmul] using hm)
      have hveq : vec y.1 = (m : ZMod ℓ) • vec x.1 := by
        apply Subtype.ext
        rw [← hm', Int.cast_smul_eq_zsmul]
        rfl
      exact hvec_not_smul x.1 y.1 hne (m : ZMod ℓ) hveq
    -- `Nat.card (Hom W W)ˣ = Nat.card W.autGroup ∣ 24`, hence `≤ 24`.
    have hdvd24 : Nat.card W.autGroup ∣ 24 := W.natCard_autGroup_dvd_twenty_four
    have hcard_units : Nat.card (Hom W.toAffine W.toAffine)ˣ = Nat.card W.autGroup :=
      (Nat.card_congr (Hom.autGroupEquivUnits (W := W.toAffine)).toEquiv).symm
    have hfin_units : Finite (Hom W.toAffine W.toAffine)ˣ := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hcard_units]
      intro h0
      rw [h0, zero_dvd_iff] at hdvd24
      norm_num at hdvd24
    have hle_units : bad.card ≤ Nat.card (Hom W.toAffine W.toAffine)ˣ := by
      let _ : Fintype (Hom W.toAffine W.toAffine)ˣ := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective u_of hu_inj
    exact hle_units.trans (hcard_units ▸ Nat.le_of_dvd (by norm_num) hdvd24)
  -- Therefore `good := fib \ bad` has at least `27 - 24 = 3` elements!
  set good := fib \ bad
  have hgood_ge3 : 3 ≤ good.card := by
    have hsub : bad ⊆ fib := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < good.card)
  have hr₁fib : r₁ ∈ fib := (Finset.mem_sdiff.mp hr₁).1
  have hr₂fib : r₂ ∈ fib := (Finset.mem_sdiff.mp hr₂).1
  have hr₃fib : r₃ ∈ fib := (Finset.mem_sdiff.mp hr₃).1
  set f₁ : Hom W.toAffine W.toAffine := Hom.ofIsogeny (α r₁ hr₁fib)
  set f₂ : Hom W.toAffine W.toAffine := Hom.ofIsogeny (α r₂ hr₂fib)
  set f₃ : Hom W.toAffine W.toAffine := Hom.ofIsogeny (α r₃ hr₃fib)
  have hT_ne : ∀ r (hr : r ∈ good),
      (Hom.ofIsogeny (α r (Finset.mem_sdiff.mp hr).1)).torsionLinearMap ℓ ≠ 0 := by
    intro r hr h0
    apply (Finset.mem_sdiff.mp hr).2
    rw [Finset.mem_filter]
    have hrfib := (Finset.mem_sdiff.mp hr).1
    exact ⟨hrfib, by simp only [hrfib, ↓reduceDIte]; exact h0⟩
  have hker_vec : ∀ r (hr : r ∈ fib),
      (Hom.ofIsogeny (α r hr)).torsionLinearMap ℓ (vec r) = 0 := by
    intro r hr
    apply Subtype.ext
    rw [Hom.torsionLinearMap_apply, ZeroMemClass.coe_zero]
    have hmem : eSelf (vec r : W.toAffine.Point) ∈ (ψ r).ker := by
      rw [hker_ψ r]; exact AddSubgroup.mem_zmultiples _
    have h0 : (Hom.ofIsogeny (ψ r)).pointMap (vec r : W.toAffine.Point) = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
      exact (mem_ker_iff_toPointHom_eq_zero (ψ r) _).mp hmem
    let _ := hψ_ell r₀
    dsimp only [α]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny,
      Hom.comp_pointMap, Hom.comp_pointMap, h0, Hom.pointMap_zero, Hom.pointMap_zero]
  -- If `Hom W W` were commutative, `f₁, f₂, f₃` would induce pairwise commuting maps on `V`,
  -- contradicting `not_pairwise_commute_of_three_distinct_kernels`.
  by_contra hcomm
  push Not at hcomm
  have hc12 : (f₁.torsionLinearMap ℓ).comp (f₂.torsionLinearMap ℓ) =
      (f₂.torsionLinearMap ℓ).comp (f₁.torsionLinearMap ℓ) := by
    rw [← Hom.torsionLinearMap_comp, ← Hom.torsionLinearMap_comp]
    exact congrArg (Hom.torsionLinearMap · ℓ) (hcomm f₁ f₂)
  have hc13 : (f₁.torsionLinearMap ℓ).comp (f₃.torsionLinearMap ℓ) =
      (f₃.torsionLinearMap ℓ).comp (f₁.torsionLinearMap ℓ) := by
    rw [← Hom.torsionLinearMap_comp, ← Hom.torsionLinearMap_comp]
    exact congrArg (Hom.torsionLinearMap · ℓ) (hcomm f₁ f₃)
  exact not_pairwise_commute_of_three_distinct_kernels b
    (f₁.torsionLinearMap ℓ) (f₂.torsionLinearMap ℓ) (f₃.torsionLinearMap ℓ)
    (hT_ne r₁ hr₁) (hT_ne r₂ hr₂) (hT_ne r₃ hr₃)
    (vec r₁) (vec r₂) (vec r₃) (hvec_ne r₁) (hvec_ne r₂) (hvec_ne r₃)
    (hker_vec r₁ hr₁fib) (hker_vec r₂ hr₂fib) (hker_vec r₃ hr₃fib)
    (hvec_not_smul r₁ r₂ h12) (hvec_not_smul r₁ r₃ h13) (hvec_not_smul r₂ r₃ h23)
    hc12 hc13

end Noncommutativity

/-! ### 2. Orthogonalization and Rational Rank Four of Noncommutative Endomorphism Rings -/

section RankFour

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]

private theorem anticomm_of_dual_eq_neg {x y : Hom W W} (hx : x.dual = -x) (hy : y.dual = -y) :
    x * y + y * x =
      -(QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) x y • (1 : Hom W W)) := by
  have h := Hom.dual_comp_add_dual_comp x y
  rw [hx, hy] at h
  change (-x) * y + (-y) * x = _ at h
  rw [neg_mul, neg_mul, ← neg_add] at h
  exact neg_eq_iff_eq_neg.mp h

private theorem dual_orthog {a x : Hom W W} (ha : a.dual = -a) (hx : x.dual = -x) :
    ((2 * (a.degree : ℤ)) • x -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x • a).dual =
    -((2 * (a.degree : ℤ)) • x -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x • a) := by
  rw [Hom.dual_sub, Hom.dual_zsmul, Hom.dual_zsmul, ha, hx]
  module

private theorem anticomm_orthog {a x : Hom W W} (ha : a.dual = -a) (hx : x.dual = -x) :
    let y := (2 * (a.degree : ℤ)) • x -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x • a
    a * y + y * a = 0 := by
  intro y
  have ha2 : a * a = -((a.degree : ℤ) • (1 : Hom W W)) :=
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg ha
  have hax : a * x + x * a =
      -(QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x • (1 : Hom W W)) :=
    anticomm_of_dual_eq_neg ha hx
  dsimp [y]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ha2]
  have h1 : (2 * (a.degree : ℤ)) • (a * x) -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x •
        -((a.degree : ℤ) • (1 : Hom W W)) +
      ((2 * (a.degree : ℤ)) • (x * a) -
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x •
        -((a.degree : ℤ) • (1 : Hom W W))) =
      (2 * (a.degree : ℤ)) • (a * x + x * a) +
      (2 * (a.degree : ℤ) * QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) a x) •
        (1 : Hom W W) := by
    rw [smul_add, smul_neg, sub_neg_eq_add, smul_smul, mul_comm (2 * (a.degree : ℤ))]
    module
  rw [h1, hax, smul_neg, smul_smul, neg_add_cancel]

/-- **Rank four of a noncommutative endomorphism ring**: if `Hom W W` is noncommutative, then
`Module.finrank ℚ (ℚ ⊗[ℤ] Hom W W) = 4`. -/
theorem finrank_rat_hom_eq_four_of_noncomm
    (hnc : ∃ f g : Hom W W, f * g ≠ g * f) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Hom W W) = 4 := by
  obtain ⟨f, g, hfg⟩ := hnc
  let tr (x : Hom W W) : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) x 1
  let im (x : Hom W W) : Hom W W := (2 : ℤ) • x - tr x • (1 : Hom W W)
  have him_dual (x : Hom W W) : (im x).dual = -im x := by
    simpa [im, tr, two_zsmul, two_nsmul] using Hom.dual_two_nsmul_sub_polar_smul_one x
  have him_nc : im f * im g ≠ im g * im f := by
    intro heq
    have h4 : (4 : ℤ) • (f * g) = (4 : ℤ) • (g * f) := by
      have hL : im f * im g = (4 : ℤ) • (f * g) - (2 * tr g) • f - (2 * tr f) • g +
          (tr f * tr g) • (1 : Hom W W) := by
        dsimp [im]
        rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul]
        have h22 : (2 : ℤ) * 2 = 4 := by norm_num
        rw [h22, mul_comm (tr f) 2]
        abel
      have hR : im g * im f = (4 : ℤ) • (g * f) - (2 * tr f) • g - (2 * tr g) • f +
          (tr g * tr f) • (1 : Hom W W) := by
        dsimp [im]
        rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul]
        have h22 : (2 : ℤ) * 2 = 4 := by norm_num
        rw [h22, mul_comm (tr g) 2]
        abel
      rw [hL, hR, mul_comm (tr g) (tr f)] at heq
      have heq1 := add_right_cancel heq
      have hsub : (4 : ℤ) • (f * g) - (4 : ℤ) • (g * f) = 0 := by
        calc (4 : ℤ) • (f * g) - (4 : ℤ) • (g * f)
            = ((4 : ℤ) • (f * g) - (2 * tr g) • f - (2 * tr f) • g) -
                ((4 : ℤ) • (g * f) - (2 * tr f) • g - (2 * tr g) • f) := by abel
          _ = 0 := by rw [heq1, sub_self]
      exact sub_eq_zero.mp hsub
    exact hfg (hom_zsmul_right_injective (by norm_num : (4 : ℤ) ≠ 0) h4)
  set i : Hom W W := im f
  have hi_dual : i.dual = -i := him_dual f
  have hi_ne : i ≠ 0 := fun h0 ↦ him_nc (by simp [i, h0])
  have hi_deg : (i.degree : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (mt (Hom.degree_eq_zero_iff i).mp hi_ne)
  set j : Hom W W := (2 * (i.degree : ℤ)) • im g -
    QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) i (im g) • i
  have hj_dual : j.dual = -j := dual_orthog hi_dual (him_dual g)
  have hij : i * j + j * i = 0 := anticomm_orthog hi_dual (him_dual g)
  have hj_ne : j ≠ 0 := by
    intro h0
    have hmul : (2 * (i.degree : ℤ)) • im g =
        QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) i (im g) • i :=
      sub_eq_zero.mp h0
    have hcomm : (2 * (i.degree : ℤ)) • (i * im g) = (2 * (i.degree : ℤ)) • (im g * i) := by
      rw [← mul_smul_comm, ← smul_mul_assoc, hmul, mul_smul_comm, smul_mul_assoc]
    exact him_nc (hom_zsmul_right_injective (mul_ne_zero (by norm_num) hi_deg) hcomm)
  have hj_deg : (j.degree : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (mt (Hom.degree_eq_zero_iff j).mp hj_ne)
  set k : Hom W W := i * j
  have hk_ne : k ≠ 0 := mul_ne_zero hi_ne hj_ne
  have hk_deg : (k.degree : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (mt (Hom.degree_eq_zero_iff k).mp hk_ne)
  have hk_dual : k.dual = -k := by
    have hji : j * i = -k := eq_neg_of_add_eq_zero_right hij
    change (i.comp j).dual = -(i * j)
    rw [Hom.dual_comp, hi_dual, hj_dual]
    change (-j) * (-i) = -(i * j)
    rw [neg_mul_neg, hji]
  have hik : i * k + k * i = 0 := by
    have hji : j * i = -(i * j) := eq_neg_of_add_eq_zero_right hij
    calc i * (i * j) + (i * j) * i = i * (i * j) + i * (j * i) := by rw [mul_assoc]
      _ = i * (i * j + -(i * j)) := by rw [hji, mul_add]
      _ = 0 := by rw [add_neg_cancel, mul_zero]
  have hjk : j * k + k * j = 0 := by
    have hji : j * i = -(i * j) := eq_neg_of_add_eq_zero_right hij
    calc j * (i * j) + (i * j) * j = (j * i) * j + (i * j) * j := by
            conv_lhs => rw [← mul_assoc j i j]
      _ = (-(i * j) + i * j) * j := by rw [hji, add_mul]
      _ = 0 := by rw [neg_add_cancel, zero_mul]
  -- Define the 4 candidate basis vectors in `ℚ ⊗[ℤ] Hom W W`.
  let vec : Fin 4 → Hom W W := ![1, i, j, k]
  let qvec : Fin 4 → ℚ ⊗[ℤ] Hom W W := fun idx ↦ (1 : ℚ) ⊗ₜ[ℤ] vec idx
  -- Step 1: `vec` is `ℤ`-linearly independent via `dual` + anticommutation.
  have hli_int : LinearIndependent ℤ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (1 : Hom W W) + c 1 • i + c 2 • j + c 3 • k = 0 := by
      simpa [vec, Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have hd := congrArg (fun x : Hom W W ↦ x + x.dual) hsum
      simp only [Hom.dual_add, Hom.dual_zsmul, Hom.one_def, Hom.dual_id, hi_dual, hj_dual,
        hk_dual, add_zero, Hom.dual_zero] at hd
      have h2c : (2 * c 0) • (1 : Hom W W) = 0 := by
        calc (2 * c 0) • (1 : Hom W W)
            = c 0 • (1 : Hom W W) + c 1 • i + c 2 • j + c 3 • k +
              (c 0 • (1 : Hom W W) + c 1 • -i + c 2 • -j + c 3 • -k) := by module
          _ = 0 := hd
      have h20 : 2 * c 0 = 0 := Hom.zsmul_id_injective (W₁ := W) (by simpa using h2c)
      omega
    rw [hc0, zero_smul, zero_add] at hsum
    have hkill : ∀ (a b d : ℤ) (u v w : Hom W W),
        u.dual = -u → v.dual = -v → w.dual = -w →
        u * v + v * u = 0 → u * w + w * u = 0 →
        u ≠ 0 → a • u + b • v + d • w = 0 → a = 0 := by
      intro a b d u v w hu hv hw huv huw hu0 hcomb
      have hmul := congrArg (fun x ↦ u * x) hcomb
      rw [mul_zero, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu] at hmul
      have hduv : (u * v).dual = -(u * v) := by
        change (u.comp v).dual = -(u * v)
        rw [Hom.dual_comp, hu, hv]
        change (-v) * (-u) = -(u * v)
        rw [neg_mul_neg]
        exact eq_neg_of_add_eq_zero_right huv
      have hduw : (u * w).dual = -(u * w) := by
        change (u.comp w).dual = -(u * w)
        rw [Hom.dual_comp, hu, hw]
        change (-w) * (-u) = -(u * w)
        rw [neg_mul_neg]
        exact eq_neg_of_add_eq_zero_right huw
      have hsym := congrArg (fun x : Hom W W ↦ x + x.dual) hmul
      simp only [Hom.dual_add, Hom.dual_zsmul, Hom.dual_neg, Hom.one_def, Hom.dual_id,
        hduv, hduw, add_zero, Hom.dual_zero] at hsym
      have h0 : (-2 * a * (u.degree : ℤ)) • (1 : Hom W W) = 0 := by
        calc (-2 * a * (u.degree : ℤ)) • (1 : Hom W W)
            = a • -((u.degree : ℤ) • (1 : Hom W W)) + b • (u * v) + d • (u * w) +
              (a • -((u.degree : ℤ) • (1 : Hom W W)) + b • -(u * v) + d • -(u * w)) := by
              module
          _ = 0 := hsym
      have hnum : -2 * a * (u.degree : ℤ) = 0 :=
        Hom.zsmul_id_injective (W₁ := W) (by simpa using h0)
      have hu_deg : (u.degree : ℤ) ≠ 0 :=
        Int.ofNat_ne_zero.mpr (mt (Hom.degree_eq_zero_iff u).mp hu0)
      rcases mul_eq_zero.mp hnum with h2a | hdeg
      · omega
      · exact absurd hdeg hu_deg
    have hc1 : c 1 = 0 :=
      hkill (c 1) (c 2) (c 3) i j k hi_dual hj_dual hk_dual hij hik hi_ne hsum
    have hc2 : c 2 = 0 := hkill (c 2) (c 1) (c 3) j i k hj_dual hi_dual hk_dual
      (by rw [add_comm]; exact hij) hjk hj_ne (by rw [← hsum]; abel)
    have hc3 : c 3 = 0 := hkill (c 3) (c 1) (c 2) k i j hk_dual hi_dual hj_dual
      (by rw [add_comm]; exact hik) (by rw [add_comm]; exact hjk) hk_ne (by rw [← hsum]; abel)
    intro idx
    fin_cases idx <;> assumption
  -- Step 2: Every `h : Hom W W` has a nonzero integer multiple in `span ℤ {1, i, j, k}`.
  have hspan_int : ∀ h : Hom W W, ∃ N : ℤ, N ≠ 0 ∧
      N • h ∈ Submodule.span ℤ (Set.range vec) := by
    intro h
    set w₀ : Hom W W := im h
    have hw0_dual : w₀.dual = -w₀ := him_dual h
    set w₁ : Hom W W := (2 * (i.degree : ℤ)) • w₀ -
      QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) i w₀ • i
    have hw1_dual : w₁.dual = -w₁ := dual_orthog hi_dual hw0_dual
    have hiw1 : i * w₁ + w₁ * i = 0 := anticomm_orthog hi_dual hw0_dual
    set w₂ : Hom W W := (2 * (j.degree : ℤ)) • w₁ -
      QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) j w₁ • j
    have hw2_dual : w₂.dual = -w₂ := dual_orthog hj_dual hw1_dual
    have hjw2 : j * w₂ + w₂ * j = 0 := anticomm_orthog hj_dual hw1_dual
    have hiw2 : i * w₂ + w₂ * i = 0 := by
      dsimp only [w₂]
      rw [mul_sub i, sub_mul _ _ i, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      have : (2 * (j.degree : ℤ)) • (i * w₁) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) j w₁ • (i * j) +
          ((2 * (j.degree : ℤ)) • (w₁ * i) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) j w₁ • (j * i)) =
          (2 * (j.degree : ℤ)) • (i * w₁ + w₁ * i) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) j w₁ • (i * j + j * i) := by
        module
      rw [this, hiw1, hij, smul_zero, smul_zero, sub_self]
    set w₃ : Hom W W := (2 * (k.degree : ℤ)) • w₂ -
      QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • k
    have hkw3 : k * w₃ + w₃ * k = 0 := anticomm_orthog hk_dual hw2_dual
    have hiw3 : i * w₃ + w₃ * i = 0 := by
      dsimp only [w₃]
      rw [mul_sub i, sub_mul _ _ i, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      have : (2 * (k.degree : ℤ)) • (i * w₂) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (i * k) +
          ((2 * (k.degree : ℤ)) • (w₂ * i) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (k * i)) =
          (2 * (k.degree : ℤ)) • (i * w₂ + w₂ * i) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (i * k + k * i) := by
        module
      rw [this, hiw2, hik, smul_zero, smul_zero, sub_self]
    have hjw3 : j * w₃ + w₃ * j = 0 := by
      dsimp only [w₃]
      rw [mul_sub j, sub_mul _ _ j, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      have : (2 * (k.degree : ℤ)) • (j * w₂) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (j * k) +
          ((2 * (k.degree : ℤ)) • (w₂ * j) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (k * j)) =
          (2 * (k.degree : ℤ)) • (j * w₂ + w₂ * j) -
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • (j * k + k * j) := by
        module
      rw [this, hjw2, hjk, smul_zero, smul_zero, sub_self]
    have hkw3_comm : k * w₃ = w₃ * k := by
      have hi' : i * w₃ = -(w₃ * i) := eq_neg_of_add_eq_zero_left hiw3
      have hj' : j * w₃ = -(w₃ * j) := eq_neg_of_add_eq_zero_left hjw3
      calc k * w₃ = i * (j * w₃) := mul_assoc i j w₃
        _ = -(i * w₃ * j) := by rw [hj', mul_neg, mul_assoc]
        _ = -(-(w₃ * i) * j) := by rw [hi']
        _ = w₃ * (i * j) := by rw [neg_mul, neg_neg, mul_assoc]
    have hw3_zero : w₃ = 0 := by
      have h2kw3 : (2 : ℤ) • (k * w₃) = (2 : ℤ) • (0 : Hom W W) := by
        rw [smul_zero, two_zsmul]
        conv_rhs => rw [← hkw3]
        rw [hkw3_comm]
      have hkw0 : k * w₃ = 0 := hom_zsmul_right_injective (by norm_num : (2 : ℤ) ≠ 0) h2kw3
      exact (mul_eq_zero.mp hkw0).resolve_left hk_ne
    set S_span := Submodule.span ℤ (Set.range vec)
    have h1_mem : (1 : Hom W W) ∈ S_span := Submodule.subset_span ⟨0, rfl⟩
    have hi_mem : i ∈ S_span := Submodule.subset_span ⟨1, rfl⟩
    have hj_mem : j ∈ S_span := Submodule.subset_span ⟨2, rfl⟩
    have hk_mem : k ∈ S_span := Submodule.subset_span ⟨3, rfl⟩
    have hw2_mem : (2 * (k.degree : ℤ)) • w₂ ∈ S_span := by
      have : (2 * (k.degree : ℤ)) • w₂ =
          QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) k w₂ • k :=
        sub_eq_zero.mp hw3_zero
      rw [this]
      exact S_span.smul_mem _ hk_mem
    have hw1_mem : (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ))) • w₁ ∈ S_span := by
      have : (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ))) • w₁ =
          (2 * (k.degree : ℤ)) • w₂ +
            (2 * (k.degree : ℤ) *
              QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) j w₁) • j := by
        dsimp only [w₂]; module
      rw [this]
      exact S_span.add_mem hw2_mem (S_span.smul_mem _ hj_mem)
    have hw0_mem :
        (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) * (2 * (i.degree : ℤ))) • w₀ ∈ S_span := by
      have : (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) * (2 * (i.degree : ℤ))) • w₀ =
          (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ))) • w₁ +
            (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) *
              QuadraticMap.polar (fun x : Hom W W ↦ (x.degree : ℤ)) i w₀) • i := by
        dsimp only [w₁]; module
      rw [this]
      exact S_span.add_mem hw1_mem (S_span.smul_mem _ hi_mem)
    set N : ℤ := 2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) * (2 * (i.degree : ℤ)) * 2
    have hN : N ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · norm_num
      · exact hk_deg
      · exact mul_ne_zero (by norm_num) hj_deg
      · exact mul_ne_zero (by norm_num) hi_deg
      · norm_num
    refine ⟨N, hN, ?_⟩
    have hh_eq : N • h =
        (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) * (2 * (i.degree : ℤ))) • w₀ +
        (2 * (k.degree : ℤ) * (2 * (j.degree : ℤ)) * (2 * (i.degree : ℤ)) * tr h) •
          (1 : Hom W W) := by
      dsimp only [N, w₀, im]; module
    rw [hh_eq]
    exact S_span.add_mem hw0_mem (S_span.smul_mem _ h1_mem)
  -- Step 3: Promote `qvec` to a `ℚ`-basis of `ℚ ⊗[ℤ] Hom W W`.
  have hq_li : LinearIndependent ℚ qvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ idx : Fin 4, (c idx).den
    have hD_pos : 0 < D := Finset.prod_pos fun idx _ ↦ (c idx).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hci : ∀ idx : Fin 4, ∃ m : ℤ, (D : ℚ) * c idx = (m : ℚ) := fun idx ↦ by
      set q := c idx
      refine ⟨q.num * ((D / q.den : ℕ) : ℤ), ?_⟩
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      conv_lhs => rw [hq]
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp [hden_ne]
      rw [← hmul]
      ring
    choose m hm using hci
    have hsum_int : (1 : ℚ) ⊗ₜ[ℤ] (∑ idx : Fin 4, m idx • vec idx) = 0 := by
      have hDhc := congrArg (fun x : ℚ ⊗[ℤ] Hom W W ↦ (D : ℚ) • x) hc
      rw [smul_zero, Finset.smul_sum] at hDhc
      rw [TensorProduct.tmul_sum]
      refine Eq.trans ?_ hDhc
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, ← hm idx]
      dsimp only [qvec]
      rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hker : ∀ y : Hom W W, (1 : ℚ) ⊗ₜ[ℤ] y = 0 → y = 0 := by
      intro y hy
      let φ : Hom W W →ₗ[ℤ] ℤ := (Hom.degreeForm W W).polarBilin y
      let ψ : ℚ ⊗[ℤ] Hom W W →ₗ[ℤ] ℚ :=
        TensorProduct.lift
          (LinearMap.mk₂ ℤ (fun (q : ℚ) (f : Hom W W) ↦ q * (φ f : ℚ))
            (fun q₁ q₂ f ↦ by simp [add_mul])
            (fun n q f ↦ by simp [zsmul_eq_mul, mul_assoc])
            (fun q f₁ f₂ ↦ by simp [map_add, mul_add])
            (fun n q f ↦ by
              rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_id, zsmul_eq_mul]
              ring))
      have h0 : ψ ((1 : ℚ) ⊗ₜ[ℤ] y) = 0 := by rw [hy, map_zero]
      change (1 : ℚ) * (φ y : ℚ) = 0 at h0
      rw [one_mul, Int.cast_eq_zero] at h0
      have h2deg : φ y = 2 * (y.degree : ℤ) := by
        dsimp only [φ]
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, Hom.degreeForm_apply,
          two_smul, two_mul]
      rw [h2deg] at h0
      have hdeg0 : y.degree = 0 := by omega
      exact (Hom.degree_eq_zero_iff y).mp hdeg0
    have hm0 : ∀ idx : Fin 4, m idx = 0 :=
      Fintype.linearIndependent_iff.mp hli_int m (hker _ hsum_int)
    intro idx
    have := hm idx
    rw [hm0 idx, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  have hq_span : Submodule.span ℚ (Set.range qvec) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul q h =>
      obtain ⟨N, hN, hNmem⟩ := hspan_int h
      rw [Submodule.mem_span_range_iff_exists_fun] at hNmem
      obtain ⟨c, hc⟩ := hNmem
      have hNQ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
      have hx_eq : q ⊗ₜ[ℤ] h = ∑ idx : Fin 4, (q * (c idx : ℚ) / (N : ℚ)) • qvec idx := by
        have h1 : (q / (N : ℚ)) ⊗ₜ[ℤ] (N • h) = q ⊗ₜ[ℤ] h := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
            mul_div_cancel₀ _ hNQ]
        rw [← h1, ← hc, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul]
        dsimp [qvec]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        congr 1; ring
      rw [hx_eq]
      exact Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  let B : Module.Basis (Fin 4) ℚ (ℚ ⊗[ℤ] Hom W W) := Module.Basis.mk hq_li hq_span.ge
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

end RankFour

/-! ### 3. Main Exported Existence Theorem -/

/-- Over every algebraically closed field `k` of odd prime characteristic `p`, there exists `l ∈ k`
with `l ≠ 0` and `l ≠ 1` such that the Legendre curve `E_l = freyCurve 1 (-l)` is elliptic and
supersingular, and `Module.finrank ℚ (ℚ ⊗[ℤ] Hom E_l E_l) = 4`. -/
theorem exists_supersingular_legendre_finrank_end_eq_four
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] :
    ∃ (l : k) (_ : (freyCurve (1 : k) (-l)).IsElliptic),
      l ≠ 0 ∧ l ≠ 1 ∧
      (freyCurve (1 : k) (-l)).IsSupersingular p ∧
      Module.finrank ℚ
        (ℚ ⊗[ℤ] TauCeti.Isogeny.Hom
          (freyCurve (1 : k) (-l)).toAffine
          (freyCurve (1 : k) (-l)).toAffine) = 4 := by
  obtain ⟨l, hell, hl0, hl1, hss⟩ := exists_supersingular_freyCurve (k := k) p hp2
  have hnc := not_comm_hom_of_isSupersingular p hp2 (freyCurve (1 : k) (-l)) hss
  exact ⟨l, hell, hl0, hl1, hss, finrank_rat_hom_eq_four_of_noncomm hnc⟩

end AlgebraicGeometry.SupersingularK3
