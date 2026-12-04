/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BohrWiener.RealAlgebra
public import PaperLib.Analysis.Fourier.BohrWiener.TorusFactorization
public import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Order.Zorn

/-!
# Bohr Character Extensions and `ℓ¹` Evaluation Characters

Provides the Zorn-lemma extension of subgroup characters `Multiplicative H →* Circle`
(`H : AddSubgroup ℝ`) to `BohrReal` and the contractive `ℂ`-algebra Bohr evaluation characters on
the discrete convolution algebra `AddLpOneAlgebra G` (`G : AddSubgroup ℝ`), all proved under
standard Lean axioms.

Functorial pushforwards on `AddLpOneAlgebra`
(`PaperLib.DiscreteConvolution.AddLpOneAlgebra.mapAddMonoidHom`), exponential commutation for
continuous algebra homomorphisms (`NormedSpace.map_exp`), and multidimensional torus logarithm
factorization
(`PaperLib.DiscreteConvolution.exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero`) are
imported from `PaperLib.Analysis.Fourier.BohrWiener.RealAlgebra`, `Mathlib`, and
`PaperLib.Analysis.Fourier.BohrWiener.TorusFactorization` rather than duplicated here.

## Main declarations

* `BohrReal.exists_extension`: every homomorphism `Multiplicative H →* Circle` from an additive
  subgroup `H : AddSubgroup ℝ` extends to a character `χ : BohrReal`.
* `DiscreteConvolution.bohrCharAlgHom`, `DiscreteConvolution.bohrCharAlgHom_apply`,
  `DiscreteConvolution.bohrCharAlgHom_single`, `DiscreteConvolution.norm_bohrCharAlgHom_le`:
  contractive `ℂ`-algebra character `AddLpOneAlgebra G →ₐ[ℂ] ℂ` associated with `χ : BohrReal`
  on `G : AddSubgroup ℝ`.
-/

public section

noncomputable section

open Complex Set

/-! ### 1. Extending subgroup characters to the Bohr compactification -/

namespace BohrReal

private lemma exists_circle_pow_eq {n : ℕ} (hn : n ≠ 0) (z : Circle) :
    ∃ w : Circle, w ^ n = z := by
  refine ⟨Circle.exp (Complex.arg (z : ℂ) / n), Circle.coe_injective ?_⟩
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : (n : ℂ) * (((Complex.arg (z : ℂ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
    push_cast; field_simp [hn0]
  rw [hexp]
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

private structure PartialCharExt (H : AddSubgroup ℝ) (φ : Multiplicative H →* Circle) where
  K : AddSubgroup ℝ
  le : H ≤ K
  ψ : Multiplicative K →* Circle
  agree : ∀ x (hx : x ∈ H),
    ψ (Multiplicative.ofAdd ⟨x, le hx⟩) = φ (Multiplicative.ofAdd ⟨x, hx⟩)

private def partialCharExtLe {H : AddSubgroup ℝ} {φ : Multiplicative H →* Circle}
    (p q : PartialCharExt H φ) : Prop :=
  ∃ hle : p.K ≤ q.K, ∀ x (hx : x ∈ p.K),
    q.ψ (Multiplicative.ofAdd ⟨x, hle hx⟩) = p.ψ (Multiplicative.ofAdd ⟨x, hx⟩)

private instance instPreorderPartialCharExt {H : AddSubgroup ℝ}
    {φ : Multiplicative H →* Circle} : Preorder (PartialCharExt H φ) where
  le := partialCharExtLe
  le_refl _ := ⟨le_rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun x hx ↦ (hqr.2 x (hpq.1 hx)).trans (hpq.2 x hx)⟩

private lemma exists_upper_bound_chain {H : AddSubgroup ℝ} {φ : Multiplicative H →* Circle}
    (c : Set (PartialCharExt H φ)) (hc : IsChain (· ≤ ·) c) :
    ∃ ub : PartialCharExt H φ, ∀ p ∈ c, p ≤ ub := by
  have htot : ∀ {p q : PartialCharExt H φ}, p ∈ c → q ∈ c → p ≤ q ∨ q ≤ p :=
    fun {p q} hp hq ↦ by
      by_cases hpq : p = q
      · exact Or.inl (hpq ▸ le_rfl)
      · exact hc hp hq hpq
  by_cases hne : c.Nonempty
  · let Ksup : AddSubgroup ℝ :=
      { carrier := ⋃ p ∈ c, (p.K : Set ℝ)
        zero_mem' := let ⟨p₀, hp₀⟩ := hne; Set.mem_biUnion hp₀ p₀.K.zero_mem
        add_mem' := fun hx hy ↦ by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
          rcases htot hp hq with hpq | hqp
          · exact Set.mem_biUnion hq (q.K.add_mem (hpq.1 hxp) hyq)
          · exact Set.mem_biUnion hp (p.K.add_mem hxp (hqp.1 hyq))
        neg_mem' := fun hx ↦ by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_biUnion hp (p.K.neg_mem hxp) }
    have hle : H ≤ Ksup := fun _ hx ↦ let ⟨p₀, hp₀⟩ := hne; Set.mem_biUnion hp₀ (p₀.le hx)
    have hwd : ∀ {x : ℝ} {p q : PartialCharExt H φ}, p ∈ c → q ∈ c →
        ∀ (hxp : x ∈ p.K) (hxq : x ∈ q.K),
        p.ψ (Multiplicative.ofAdd ⟨x, hxp⟩) = q.ψ (Multiplicative.ofAdd ⟨x, hxq⟩) := by
      intro x p q hp hq hxp hxq
      rcases htot hp hq with hpq | hqp
      · exact (hpq.2 x hxp).symm
      · exact hqp.2 x hxq
    let eval : Ksup → Circle := fun x ↦
      let hx := Set.mem_iUnion₂.mp x.2
      hx.choose.ψ (Multiplicative.ofAdd ⟨x.1, hx.choose_spec.2⟩)
    have heval_eq : ∀ {x : ℝ} {p : PartialCharExt H φ} (hp : p ∈ c) (hxp : x ∈ p.K)
        (hxK : x ∈ Ksup), eval ⟨x, hxK⟩ = p.ψ (Multiplicative.ofAdd ⟨x, hxp⟩) := fun hp hxp hxK ↦
      let hx := Set.mem_iUnion₂.mp hxK; hwd hx.choose_spec.1 hp hx.choose_spec.2 hxp
    let ψsup : Multiplicative Ksup →* Circle :=
      { toFun x := eval x.toAdd
        map_one' := by
          obtain ⟨p₀, hp₀⟩ := hne
          change eval ⟨0, Ksup.zero_mem⟩ = 1
          rw [heval_eq hp₀ p₀.K.zero_mem]; exact p₀.ψ.map_one
        map_mul' x y := by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.toAdd.2
          obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp y.toAdd.2
          change eval ⟨x.toAdd.1 + y.toAdd.1, Ksup.add_mem x.toAdd.2 y.toAdd.2⟩ =
            eval x.toAdd * eval y.toAdd
          rcases htot hp hq with hpq | hqp
          · rw [heval_eq hq (q.K.add_mem (hpq.1 hxp) hyq), heval_eq hq (hpq.1 hxp),
              heval_eq hq hyq, ← q.ψ.map_mul]; rfl
          · rw [heval_eq hp (p.K.add_mem hxp (hqp.1 hyq)), heval_eq hp hxp,
              heval_eq hp (hqp.1 hyq), ← p.ψ.map_mul]; rfl }
    refine ⟨⟨Ksup, hle, ψsup, fun x hx ↦ ?_⟩, fun p hp ↦ ⟨fun x hx ↦ Set.mem_biUnion hp hx,
      fun x hx ↦ heval_eq hp hx _⟩⟩
    obtain ⟨p₀, hp₀⟩ := hne
    change eval ⟨x, hle hx⟩ = φ (Multiplicative.ofAdd ⟨x, hx⟩)
    rw [heval_eq hp₀ (p₀.le hx), p₀.agree x hx]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨⟨H, le_rfl, φ, fun _ _ ↦ rfl⟩, fun _ hp ↦ (Set.notMem_empty _ hp).elim⟩

private lemma exists_strict_ext_of_not_mem {H : AddSubgroup ℝ} {φ : Multiplicative H →* Circle}
    (M : PartialCharExt H φ) (a : ℝ) :
    ∃ N : PartialCharExt H φ, M ≤ N ∧ a ∈ N.K := by
  classical
  let K' : AddSubgroup ℝ := M.K ⊔ AddSubgroup.zmultiples a
  have hMK : M.K ≤ K' := le_sup_left
  have haK' : a ∈ K' :=
    AddSubgroup.mem_sup.mpr ⟨0, M.K.zero_mem, a, AddSubgroup.mem_zmultiples a, zero_add a⟩
  have hdecomp : ∀ x ∈ K', ∃ p : ℝ × ℤ, p.1 ∈ M.K ∧ x = p.1 + p.2 • a := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨(y, k), hy, rfl⟩
  have hw_ex : ∃ w : Circle, ∀ (k : ℤ) (hk : k • a ∈ M.K),
      M.ψ (Multiplicative.ofAdd ⟨k • a, hk⟩) = w ^ k := by
    by_cases hmult : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • a ∈ M.K
    · set n₀ : ℕ := Nat.find hmult
      have hn₀ := Nat.find_spec hmult
      obtain ⟨w, hw⟩ := exists_circle_pow_eq hn₀.1.ne'
        (M.ψ (Multiplicative.ofAdd ⟨(n₀ : ℤ) • a, hn₀.2⟩))
      refine ⟨w, fun k hk ↦ ?_⟩
      let r : ℤ := k % (n₀ : ℤ)
      let q : ℤ := k / (n₀ : ℤ)
      have hdiv : (n₀ : ℤ) * q + r = k := Int.mul_ediv_add_emod k (n₀ : ℤ)
      have hr_mem : r • a ∈ M.K := by
        rw [show r • a = k • a - q • ((n₀ : ℤ) • a) by
          rw [← hdiv, add_zsmul, mul_zsmul, zsmul_comm]; ring_nf]
        exact M.K.sub_mem hk (M.K.zsmul_mem hn₀.2 q)
      have hr0 : 0 ≤ r := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn₀.1.ne')
      have hr_lt : r < n₀ := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn₀.1)
      have hr_eq : r = 0 := by
        by_contra hr_ne
        exact Nat.find_min hmult (by omega : r.natAbs < n₀)
          ⟨Int.natAbs_pos.mpr hr_ne, by rw [Int.natAbs_of_nonneg hr0]; exact hr_mem⟩
      have hq : k = (n₀ : ℤ) * q := by linarith
      have hk_eq : (Multiplicative.ofAdd ⟨k • a, hk⟩ : Multiplicative M.K) =
          (Multiplicative.ofAdd ⟨(n₀ : ℤ) • a, hn₀.2⟩) ^ q := by
        apply Multiplicative.toAdd.injective; ext
        change k • a = q • ((n₀ : ℤ) • a)
        rw [hq, mul_comm, mul_zsmul]
      rw [hk_eq, map_zpow, ← hw, hq, ← zpow_natCast, ← zpow_mul]
    · push Not at hmult
      refine ⟨1, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
        · exfalso
          exact hmult k.natAbs (Int.natAbs_pos.mpr hkneg.ne)
            (by rw [Int.ofNat_natAbs_of_nonpos hkneg.le, neg_zsmul]; exact M.K.neg_mem hk)
        · rfl
        · exfalso
          exact hmult k.natAbs (Int.natAbs_pos.mpr hkpos.ne')
            (by rw [Int.natAbs_of_nonneg hkpos.le]; exact hk)
      subst hk0
      have h0 : (Multiplicative.ofAdd ⟨(0 : ℤ) • a, hk⟩ : Multiplicative M.K) = 1 := by
        apply Multiplicative.toAdd.injective; ext; simp
      rw [h0, map_one, zpow_zero]
  obtain ⟨w, hw⟩ := hw_ex
  have huniq : ∀ {y₁ y₂ : ℝ} {k₁ k₂ : ℤ} (hy₁ : y₁ ∈ M.K) (hy₂ : y₂ ∈ M.K),
      y₁ + k₁ • a = y₂ + k₂ • a →
      M.ψ (Multiplicative.ofAdd ⟨y₁, hy₁⟩) * w ^ k₁ =
        M.ψ (Multiplicative.ofAdd ⟨y₂, hy₂⟩) * w ^ k₂ := by
    intro y₁ y₂ k₁ k₂ hy₁ hy₂ heq
    have hdiff : (k₁ - k₂) • a = y₂ - y₁ := by rw [sub_zsmul]; linarith
    have hmem : (k₁ - k₂) • a ∈ M.K := hdiff ▸ M.K.sub_mem hy₂ hy₁
    have hψ_add : M.ψ (Multiplicative.ofAdd ⟨y₂, hy₂⟩) =
        M.ψ (Multiplicative.ofAdd ⟨y₁, hy₁⟩) *
          M.ψ (Multiplicative.ofAdd ⟨(k₁ - k₂) • a, hmem⟩) := by
      rw [← map_mul]; congr 1; apply Multiplicative.toAdd.injective; ext; simp [hdiff]
    rw [hψ_add, hw (k₁ - k₂) hmem, mul_assoc, ← zpow_add, sub_add_cancel]
  let eval : K' → Circle := fun x ↦
    let h := hdecomp x.1 x.2
    M.ψ (Multiplicative.ofAdd ⟨h.choose.1, h.choose_spec.1⟩) * w ^ h.choose.2
  have heval_eq : ∀ {x : ℝ} (hx : x ∈ K') {y : ℝ} (hy : y ∈ M.K) (k : ℤ),
      x = y + k • a → eval ⟨x, hx⟩ = M.ψ (Multiplicative.ofAdd ⟨y, hy⟩) * w ^ k := by
    intro x hx y hy k hxy
    have h := hdecomp x hx
    exact huniq h.choose_spec.1 hy (h.choose_spec.2.symm.trans hxy)
  let ψ' : Multiplicative K' →* Circle :=
    { toFun := fun x ↦ eval x.toAdd
      map_one' := by
        change eval ⟨0, K'.zero_mem⟩ = 1
        rw [heval_eq K'.zero_mem M.K.zero_mem 0 (by simp), zpow_zero, mul_one]
        exact M.ψ.map_one
      map_mul' := fun x y ↦ by
        obtain ⟨⟨yx, kx⟩, hyx, hxeq⟩ := hdecomp x.toAdd.1 x.toAdd.2
        obtain ⟨⟨yy, ky⟩, hyy, hyeq⟩ := hdecomp y.toAdd.1 y.toAdd.2
        have hsum : x.toAdd.1 + y.toAdd.1 = (yx + yy) + (kx + ky) • a := by
          rw [hxeq, hyeq, add_zsmul]; ring
        change eval ⟨x.toAdd.1 + y.toAdd.1, K'.add_mem x.toAdd.2 y.toAdd.2⟩ =
          eval x.toAdd * eval y.toAdd
        rw [heval_eq _ (M.K.add_mem hyx hyy) (kx + ky) hsum, heval_eq x.toAdd.2 hyx kx hxeq,
          heval_eq y.toAdd.2 hyy ky hyeq, zpow_add]
        have hmul : M.ψ (Multiplicative.ofAdd ⟨yx + yy, M.K.add_mem hyx hyy⟩) =
            M.ψ (Multiplicative.ofAdd ⟨yx, hyx⟩) * M.ψ (Multiplicative.ofAdd ⟨yy, hyy⟩) := by
          rw [← map_mul]; rfl
        rw [hmul]; exact mul_mul_mul_comm _ _ _ _ }
  have hagreeMK : ∀ x (hx : x ∈ M.K),
      ψ' (Multiplicative.ofAdd ⟨x, hMK hx⟩) = M.ψ (Multiplicative.ofAdd ⟨x, hx⟩) := fun x hx ↦ by
    change eval ⟨x, hMK hx⟩ = _
    rw [heval_eq (hMK hx) hx 0 (by simp), zpow_zero, mul_one]
  refine ⟨⟨K', M.le.trans hMK, ψ', fun x hx ↦ (hagreeMK x (M.le hx)).trans (M.agree x hx)⟩,
    ⟨hMK, hagreeMK⟩, haK'⟩

/-- **Extension of subgroup characters to the Bohr compactification**: every homomorphism
`φ : Multiplicative H →* Circle` from an additive subgroup `H : AddSubgroup ℝ` extends to an
element `χ : BohrReal`. -/
theorem exists_extension (H : AddSubgroup ℝ) (φ : Multiplicative H →* Circle) :
    ∃ χ : BohrReal, ∀ x (hx : x ∈ H), χ x = φ (Multiplicative.ofAdd ⟨x, hx⟩) := by
  obtain ⟨M, hmax⟩ := zorn_le₀ (Set.univ : Set (PartialCharExt H φ)) (fun c _ hc ↦ by
    obtain ⟨ub, hub⟩ := exists_upper_bound_chain c hc
    exact ⟨ub, Set.mem_univ ub, hub⟩)
  have hM_top : M.K = ⊤ := by
    rw [eq_top_iff]; intro a _; by_contra ha
    obtain ⟨N, hMN, haN⟩ := exists_strict_ext_of_not_mem M a
    exact ha ((hmax.le_of_ge (Set.mem_univ N) hMN).1 haN)
  refine ⟨⟨fun t ↦ M.ψ (Multiplicative.ofAdd ⟨t, hM_top ▸ trivial⟩), ?_, ?_⟩, fun x hx ↦ ?_⟩
  · exact M.ψ.map_one
  · intro x y
    have hadd : (Multiplicative.ofAdd ⟨x + y, hM_top ▸ trivial⟩ : Multiplicative M.K) =
        Multiplicative.ofAdd ⟨x, hM_top ▸ trivial⟩ *
          Multiplicative.ofAdd ⟨y, hM_top ▸ trivial⟩ := rfl
    rw [hadd, map_mul]
  · change M.ψ (Multiplicative.ofAdd ⟨x, hM_top ▸ trivial⟩) = φ (Multiplicative.ofAdd ⟨x, hx⟩)
    have heq : (Multiplicative.ofAdd ⟨x, hM_top ▸ trivial⟩ : Multiplicative M.K) =
        Multiplicative.ofAdd ⟨x, M.le hx⟩ := rfl
    rw [heq]; exact M.agree x hx

end BohrReal

/-! ### 2. Bohr evaluation characters on `AddLpOneAlgebra G` -/

namespace DiscreteConvolution

private lemma summable_ofConv_mul_bohr (G : AddSubgroup ℝ) (χ : BohrReal)
    (a : AddLpOneAlgebra G) : Summable fun g : G ↦ a.ofConv g * (χ g.1 : ℂ) :=
  Summable.of_norm <| by
    simpa only [norm_mul, Circle.norm_coe, mul_one] using a.summable_norm_ofConv

/-- Unital `ℂ`-algebra character on `AddLpOneAlgebra G` (`G : AddSubgroup ℝ`) given by pairing
with a Bohr compactification character `χ : BohrReal`. -/
def bohrCharAlgHom (G : AddSubgroup ℝ) (χ : BohrReal) : AddLpOneAlgebra G →ₐ[ℂ] ℂ :=
  let toCLM : AddLpOneAlgebra G →L[ℂ] ℂ :=
    { toFun a := ∑' g : G, a.ofConv g * (χ g.1 : ℂ)
      map_add' a b := by
        simp only [AddLpOneAlgebra.ofConv_add_apply, add_mul]
        exact (summable_ofConv_mul_bohr G χ a).tsum_add (summable_ofConv_mul_bohr G χ b)
      map_smul' c a := by
        simp only [RingHom.id_apply, AddLpOneAlgebra.ofConv_smul_apply, mul_assoc, smul_eq_mul]
        exact (summable_ofConv_mul_bohr G χ a).tsum_mul_left c
      cont := AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun a : AddLpOneAlgebra G ↦ ∑' g : G, a.ofConv g * (χ g.1 : ℂ))
          fun a b ↦ by
            simp only [AddLpOneAlgebra.ofConv_add_apply, add_mul]
            exact (summable_ofConv_mul_bohr G χ a).tsum_add (summable_ofConv_mul_bohr G χ b))
        1 fun a ↦ by
          rw [one_mul, ← a.tsum_norm_ofConv]
          exact (norm_tsum_le_tsum_norm (summable_ofConv_mul_bohr G χ a).norm).trans_eq
            (tsum_congr fun g ↦ by rw [norm_mul, Circle.norm_coe, mul_one]) }
  have hsingle (g : G) (c : ℂ) : toCLM (AddLpOneAlgebra.single g c) = c * (χ g.1 : ℂ) := by
    change ∑' h : G, (AddLpOneAlgebra.single g c).ofConv h * (χ h.1 : ℂ) = _
    rw [tsum_eq_single g (fun h hh ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne c hh, zero_mul]),
      AddLpOneAlgebra.ofConv_single_self]
  have hmul_single (g : G) (c : ℂ) (b : AddLpOneAlgebra G) :
      toCLM (AddLpOneAlgebra.single g c * b) = toCLM (AddLpOneAlgebra.single g c) * toCLM b := by
    let LHS := toCLM.comp (ContinuousLinearMap.mul ℂ (AddLpOneAlgebra G)
      (AddLpOneAlgebra.single g c))
    let RHS := (ContinuousLinearMap.mul ℂ ℂ (toCLM (AddLpOneAlgebra.single g c))).comp toCLM
    have hL := (AddLpOneAlgebra.hasSum_single b).mapL LHS
    have hR := (AddLpOneAlgebra.hasSum_single b).mapL RHS
    have hterm : (fun h : G ↦ LHS (AddLpOneAlgebra.single h (b.ofConv h))) =
        fun h : G ↦ RHS (AddLpOneAlgebra.single h (b.ofConv h)) := funext fun h ↦ by
      dsimp only [LHS, RHS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
      rw [AddLpOneAlgebra.single_mul_single, hsingle, hsingle, hsingle, AddSubgroup.coe_add,
        χ.map_add, Circle.coe_mul]; ring
    exact (hterm ▸ hL).unique hR
  { toFun := toCLM
    map_one' := by
      rw [AddLpOneAlgebra.one_def, hsingle, ZeroMemClass.coe_zero, χ.map_zero, Circle.coe_one,
        mul_one]
    map_mul' a b := by
      let LHS := toCLM.comp ((ContinuousLinearMap.mul ℂ (AddLpOneAlgebra G)).flip b)
      let RHS := ((ContinuousLinearMap.mul ℂ ℂ).flip (toCLM b)).comp toCLM
      have hL := (AddLpOneAlgebra.hasSum_single a).mapL LHS
      have hR := (AddLpOneAlgebra.hasSum_single a).mapL RHS
      have hterm : (fun g : G ↦ LHS (AddLpOneAlgebra.single g (a.ofConv g))) =
          fun g : G ↦ RHS (AddLpOneAlgebra.single g (a.ofConv g)) := funext fun g ↦
        hmul_single g (a.ofConv g) b
      exact (hterm ▸ hL).unique hR
    map_zero' := toCLM.map_zero
    map_add' := toCLM.map_add
    commutes' c := by
      rw [AddLpOneAlgebra.algebraMap_eq_single, hsingle, ZeroMemClass.coe_zero, χ.map_zero,
        Circle.coe_one, mul_one, Algebra.algebraMap_self_apply] }

/-- Evaluation of `bohrCharAlgHom`. -/
theorem bohrCharAlgHom_apply (G : AddSubgroup ℝ) (χ : BohrReal)
    (a : AddLpOneAlgebra G) : bohrCharAlgHom G χ a = ∑' g : G, a.ofConv g * (χ g.1 : ℂ) := by
  rw [bohrCharAlgHom]; rfl

/-- Evaluation of `bohrCharAlgHom` on a point-mass generator. -/
@[simp]
theorem bohrCharAlgHom_single (G : AddSubgroup ℝ) (χ : BohrReal) (g : G) (c : ℂ) :
    bohrCharAlgHom G χ (AddLpOneAlgebra.single g c) = c * (χ g.1 : ℂ) := by
  rw [bohrCharAlgHom_apply, tsum_eq_single g (fun h hh ↦ by
    rw [AddLpOneAlgebra.ofConv_single_of_ne c hh, zero_mul]), AddLpOneAlgebra.ofConv_single_self]

/-- Contractivity of `bohrCharAlgHom`. -/
theorem norm_bohrCharAlgHom_le (G : AddSubgroup ℝ) (χ : BohrReal) (a : AddLpOneAlgebra G) :
    ‖bohrCharAlgHom G χ a‖ ≤ ‖a‖ := by
  rw [bohrCharAlgHom_apply, ← a.tsum_norm_ofConv]
  exact (norm_tsum_le_tsum_norm (summable_ofConv_mul_bohr G χ a).norm).trans_eq
    (tsum_congr fun g ↦ by rw [norm_mul, Circle.norm_coe, mul_one])

end DiscreteConvolution

end
