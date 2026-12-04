module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.EndoscopicEmbeddings
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Elliptic Endoscopic Triples and Outer Automorphism Groups for $U_{E/F}(n)$

This module classifies elliptic endoscopic triples and computes outer automorphism groups for the
quasi-split unitary group $U_{E/F}(n)$ on the dual side $\widehat{G^*} = \mathrm{GL}_n(\mathbb{C})$
under standard Lean axioms, building on `EndoscopicEmbeddings`:

1. **Classification of elliptic endoscopic triples**:
   defines `EllipticEndoscopicTriple`, `canonicalEllipticTriple`, and `AreIsoEndoscopicTriples`,
   and proves `ellipticEndoscopicClassEquiv` onto `{ p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = n }`.
2. **Outer automorphism groups and concrete witnesses**:
   defines `endoscopicAutSubgroup`, `endoscopicInnerSubgroup`, and `EndoscopicOut`, proves
   `unitaryEndoscopicOutEquiv`, `unitaryEndoscopicOutTrivialEquiv`, and
   `unitaryEndoscopicOut_dichotomy`, and establishes the $n = 2$, $W = \mathbb{Z}/4\mathbb{Z}$
   non-vacuity witness `exists_nontrivial_u2_endoscopic_witness`.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 4. Classification of Elliptic Endoscopic Triples and Outer Automorphism Groups -/

section ClassificationAndOut

private lemma gl_smul_mul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * h = u • (g * h) := by
  apply Units.ext; simp [Units.val_smul, smul_mul_assoc]

private lemma gl_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    g * (u • h) = u • (g * h) := by
  apply Units.ext; simp [Units.val_smul, mul_smul_comm]

private lemma gl_smul_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u v : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * (v • h) = (u * v) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, smul_smul]

private lemma units_map_intCast_neg_one :
    Units.map (Int.castRingHom ℂ).toMonoidHom (-1) = (-1 : ℂˣ) :=
  Units.ext (by simp)

private lemma mem_center_gl_iff (R : Type*) [CommRing R] (n : ℕ) (g : GL (Fin n) R) :
    g ∈ Subgroup.center (GL (Fin n) R) ↔ ∃ c : Rˣ, g = c • (1 : GL (Fin n) R) := by
  constructor
  · intro hg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, Subsingleton.elim _ _⟩
    · have hcomm : ∀ x : GL (Fin n) R, x * g = g * x := Subgroup.mem_center_iff.mp hg
      have helem : ∀ i j : Fin n, i ≠ j →
          (g : Matrix (Fin n) (Fin n) R) * Matrix.single i j 1 =
            Matrix.single i j 1 * (g : Matrix (Fin n) (Fin n) R) := by
        intro i j hij
        have hE := congrArg (fun x : GL (Fin n) R ↦ (x : Matrix (Fin n) (Fin n) R))
          (hcomm (elemTransvectionGL R hij))
        simp only [Matrix.GeneralLinearGroup.coe_mul, coe_elemTransvectionGL, add_mul, mul_add,
          Matrix.one_mul, Matrix.mul_one] at hE
        exact (add_left_cancel hE).symm
      have hdiag : ∀ a b : Fin n, a ≠ b → (g : Matrix (Fin n) (Fin n) R) a b = 0 := by
        intro a b hab
        have h := congrFun (congrFun (helem b a hab.symm) b) b
        rw [Matrix.mul_apply, Matrix.mul_apply] at h
        have hl : ∑ k : Fin n, (g : Matrix _ _ R) b k * Matrix.single b a (1 : R) k b = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            simp only [Matrix.single_apply]
            split_ifs with hk
            · exact absurd hk.2 hab
            · simp
        have hr : ∑ k : Fin n, Matrix.single b a (1 : R) b k * (g : Matrix _ _ R) k b =
            (g : Matrix _ _ R) a b := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hmem; exact absurd (Finset.mem_univ a) hmem
        rw [hl, hr] at h; exact h.symm
      have hconst : ∀ a b : Fin n,
          (g : Matrix (Fin n) (Fin n) R) a a = (g : Matrix (Fin n) (Fin n) R) b b := by
        intro a b
        by_cases hab : a = b
        · subst hab; rfl
        · have h := congrFun (congrFun (helem a b hab) a) b
          rw [Matrix.mul_apply, Matrix.mul_apply] at h
          have hl : ∑ k : Fin n, (g : Matrix _ _ R) a k * Matrix.single a b (1 : R) k b =
              (g : Matrix _ _ R) a a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          have hr : ∑ k : Fin n, Matrix.single a b (1 : R) a k * (g : Matrix _ _ R) k b =
              (g : Matrix _ _ R) b b := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hmem; exact absurd (Finset.mem_univ b) hmem
          rw [hl, hr] at h; exact h
      let i0 : Fin n := ⟨0, hn⟩
      let c0 : R := (g : Matrix (Fin n) (Fin n) R) i0 i0
      let d0 : R := ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i0 i0
      have hcd : c0 * d0 = 1 := by
        have h := congrFun (congrFun g.val_inv i0) i0
        rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h
        · simpa [c0, d0] using h
        · intro k _ hk; rw [hdiag i0 k hk.symm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      have hdc : d0 * c0 = 1 := by
        have h := congrFun (congrFun g.inv_val i0) i0
        rw [Matrix.mul_apply, Finset.sum_eq_single i0] at h
        · simpa [c0, d0] using h
        · intro k _ hk; rw [hdiag k i0 hk, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      refine ⟨⟨c0, d0, hcd, hdc⟩, ?_⟩
      apply Matrix.GeneralLinearGroup.ext; intro a b
      rw [gl_smul_one_apply]
      by_cases hab : a = b
      · subst hab; simpa [c0] using hconst a i0
      · simp [hdiag a b hab, hab]
  · rintro ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff]; intro x
    rw [gl_mul_smul, gl_smul_mul, mul_one, one_mul]

/-- Canonical structure bundling an **elliptic endoscopic datum** $(n_1, n_2, s, u_0)$ for
$U_{E/F}(n)$. -/
structure EllipticEndoscopicTriple (n : ℕ) where
  /-- First unitary block rank $n_1$. -/
  n₁ : ℕ
  /-- Second unitary block rank $n_2$. -/
  n₂ : ℕ
  /-- Rank partition identity $n_1 + n_2 = n$. -/
  sum_eq : n₁ + n₂ = n
  /-- Endoscopic semisimple element $s \in \mathrm{GL}_n(\mathbb{C})$. -/
  s : GL (Fin n) ℂ
  /-- Intertwining element $u_0 \in \mathrm{GL}_n(\mathbb{C})$. -/
  u₀ : GL (Fin n) ℂ
  /-- Exact centralizer equality $Z_{\mathrm{GL}_n(\mathbb{C})}(s) =
  \mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})$. -/
  centralizer_eq :
    Subgroup.centralizer ({s} : Set (GL (Fin n) ℂ)) =
      ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr sum_eq)).toMonoidHom.comp
        (blockDiagGL ℂ n₁ n₂)).range
  /-- Twisting invariance $u_0 \theta(s) u_0^{-1} = s$. -/
  theta_s_eq : u₀ * pinnedTheta (RingHom.id ℂ) n s * u₀⁻¹ = s
  /-- Intertwining law of $u_0$ on $\mathrm{GL}_{n_1}(\mathbb{C}) \times
  \mathrm{GL}_{n_2}(\mathbb{C})$. -/
  intertwine : ∀ (g₁ : GL (Fin n₁) ℂ) (g₂ : GL (Fin n₂) ℂ),
    u₀ * pinnedTheta (RingHom.id ℂ) n
        (Matrix.GeneralLinearGroup.reindex ℂ (finCongr sum_eq)
          (blockDiagGL ℂ n₁ n₂ (g₁, g₂))) * u₀⁻¹ =
      Matrix.GeneralLinearGroup.reindex ℂ (finCongr sum_eq)
        (blockDiagGL ℂ n₁ n₂
          (pinnedTheta (RingHom.id ℂ) n₁ g₁, pinnedTheta (RingHom.id ℂ) n₂ g₂))
  /-- Parity cocycle condition $u_0 \theta(u_0) = \mathrm{diag}((-1)^{n_2} I_{n_1},
  (-1)^{n_1} I_{n_2})$. -/
  parity :
    u₀ * pinnedTheta (RingHom.id ℂ) n u₀ =
      Matrix.GeneralLinearGroup.reindex ℂ (finCongr sum_eq)
        (blockDiagGL ℂ n₁ n₂
          ((-1 : ℂˣ) ^ n₂ • (1 : GL (Fin n₁) ℂ),
           (-1 : ℂˣ) ^ n₁ • (1 : GL (Fin n₂) ℂ)))

@[ext]
theorem EllipticEndoscopicTriple.ext {n : ℕ} {t₁ t₂ : EllipticEndoscopicTriple n}
    (h₁ : t₁.n₁ = t₂.n₁) (h₂ : t₁.n₂ = t₂.n₂) (hs : t₁.s = t₂.s) (hu : t₁.u₀ = t₂.u₀) :
    t₁ = t₂ := by
  rcases t₁ with ⟨n₁, n₂, sum_eq, s, u₀, hcent, hts, hint, hpar⟩
  rcases t₂ with ⟨n₁', n₂', sum_eq', s', u₀', hcent', hts', hint', hpar'⟩
  dsimp only at h₁ h₂ hs hu
  subst h₁; subst h₂; subst hs; subst hu
  rfl

/-- Canonical standard `EllipticEndoscopicTriple n` attached to any partition $n_1 + n_2 = n$. -/
def canonicalEllipticTriple {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    EllipticEndoscopicTriple n where
  n₁ := n₁
  n₂ := n₂
  sum_eq := hsum
  s := Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (endoscopicSignMatrix n₁ n₂)
  u₀ := Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (endoscopicTwistingElement n₁ n₂)
  centralizer_eq := by
    subst hsum; ext g
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mem_range,
      finCongr_refl, Matrix.GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply]
    rw [eq_comm, commute_endoscopicSignMatrix_iff_mem_range]; rfl
  theta_s_eq := by
    subst hsum
    simpa only [finCongr_refl, Matrix.GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply] using
      endoscopicTwistingElement_intertwine_sign n₁ n₂
  intertwine g₁ g₂ := by
    subst hsum
    simpa only [finCongr_refl, Matrix.GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply] using
      endoscopicTwistingElement_intertwine_blockDiagGL n₁ n₂ g₁ g₂
  parity := by
    subst hsum
    simpa only [finCongr_refl, Matrix.GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply] using
      endoscopicTwistingElement_parity n₁ n₂

@[simp, grind =]
theorem canonicalEllipticTriple_n₁ {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (canonicalEllipticTriple n₁ n₂ hsum).n₁ = n₁ := by
  unfold canonicalEllipticTriple; rfl

@[simp, grind =]
theorem canonicalEllipticTriple_n₂ {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (canonicalEllipticTriple n₁ n₂ hsum).n₂ = n₂ := by
  unfold canonicalEllipticTriple; rfl

@[simp, grind =]
theorem canonicalEllipticTriple_s {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (canonicalEllipticTriple n₁ n₂ hsum).s =
      Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum) (endoscopicSignMatrix n₁ n₂) := by
  unfold canonicalEllipticTriple; rfl

@[simp, grind =]
theorem canonicalEllipticTriple_u₀ {n : ℕ} (n₁ n₂ : ℕ) (hsum : n₁ + n₂ = n) :
    (canonicalEllipticTriple n₁ n₂ hsum).u₀ =
      Matrix.GeneralLinearGroup.reindex ℂ (finCongr hsum)
        (endoscopicTwistingElement n₁ n₂) := by
  unfold canonicalEllipticTriple; rfl

private lemma s_eq_pm_endoscopicSignMatrix {n : ℕ} (t : EllipticEndoscopicTriple n) :
    ∃ ε : ℤˣ, t.s =
      Units.map (Int.castRingHom ℂ).toMonoidHom ε •
        Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)
          (endoscopicSignMatrix t.n₁ t.n₂) := by
  have hs_mem : t.s ∈ Subgroup.centralizer ({t.s} : Set (GL (Fin n) ℂ)) := by
    simp [Subgroup.mem_centralizer_iff]
  rw [t.centralizer_eq] at hs_mem
  obtain ⟨⟨s₁, s₂⟩, hs_eq⟩ := hs_mem
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply] at hs_eq
  have hs₁_center : s₁ ∈ Subgroup.center (GL (Fin t.n₁) ℂ) := by
    rw [Subgroup.mem_center_iff]; intro g₁
    have hg1 : Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)
          (blockDiagGL ℂ t.n₁ t.n₂ (g₁, 1)) ∈
        Subgroup.centralizer ({t.s} : Set (GL (Fin n) ℂ)) := by
      rw [t.centralizer_eq]; exact ⟨(g₁, 1), rfl⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hg1) t.s rfl
    rw [← hs_eq] at hcomm
    have hcomm' : blockDiagGL ℂ t.n₁ t.n₂ (s₁, s₂) * blockDiagGL ℂ t.n₁ t.n₂ (g₁, 1) =
        blockDiagGL ℂ t.n₁ t.n₂ (g₁, 1) * blockDiagGL ℂ t.n₁ t.n₂ (s₁, s₂) :=
      (Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)).injective
        (by simpa only [map_mul] using hcomm)
    rw [← map_mul, ← map_mul] at hcomm'
    exact (congrArg Prod.fst (blockDiagGL_injective ℂ t.n₁ t.n₂ hcomm')).symm
  have hs₂_center : s₂ ∈ Subgroup.center (GL (Fin t.n₂) ℂ) := by
    rw [Subgroup.mem_center_iff]; intro g₂
    have hg2 : Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)
          (blockDiagGL ℂ t.n₁ t.n₂ (1, g₂)) ∈
        Subgroup.centralizer ({t.s} : Set (GL (Fin n) ℂ)) := by
      rw [t.centralizer_eq]; exact ⟨(1, g₂), rfl⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hg2) t.s rfl
    rw [← hs_eq] at hcomm
    have hcomm' : blockDiagGL ℂ t.n₁ t.n₂ (s₁, s₂) * blockDiagGL ℂ t.n₁ t.n₂ (1, g₂) =
        blockDiagGL ℂ t.n₁ t.n₂ (1, g₂) * blockDiagGL ℂ t.n₁ t.n₂ (s₁, s₂) :=
      (Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)).injective
        (by simpa only [map_mul] using hcomm)
    rw [← map_mul, ← map_mul] at hcomm'
    exact (congrArg Prod.snd (blockDiagGL_injective ℂ t.n₁ t.n₂ hcomm')).symm
  obtain ⟨a, rfl⟩ := (mem_center_gl_iff ℂ t.n₁ s₁).mp hs₁_center
  obtain ⟨b, rfl⟩ := (mem_center_gl_iff ℂ t.n₂ s₂).mp hs₂_center
  have htheta : t.u₀ * pinnedTheta (RingHom.id ℂ) n t.s * t.u₀⁻¹ =
      Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)
        (blockDiagGL ℂ t.n₁ t.n₂
          (a⁻¹ • (1 : GL (Fin t.n₁) ℂ), b⁻¹ • (1 : GL (Fin t.n₂) ℂ))) := by
    have h1 := t.intertwine (a • (1 : GL (Fin t.n₁) ℂ)) (b • (1 : GL (Fin t.n₂) ℂ))
    rwa [hs_eq, pinnedTheta_scalar_one, pinnedTheta_scalar_one] at h1
  rw [t.theta_s_eq, ← hs_eq] at htheta
  have hpair := (scalar_blockDiagGL_inj_iff t.n₁ t.n₂ a b a⁻¹ b⁻¹).mp
    ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)).injective htheta)
  have ha_sq : 1 ≤ t.n₁ → a = 1 ∨ a = -1 := fun hn₁ ↦ by
    apply (units_sq_eq_one_iff a).mp
    rw [sq]; nth_rw 2 [hpair.1 hn₁]; exact mul_inv_cancel a
  have hb_sq : 1 ≤ t.n₂ → b = 1 ∨ b = -1 := fun hn₂ ↦ by
    apply (units_sq_eq_one_iff b).mp
    rw [sq]; nth_rw 2 [hpair.2 hn₂]; exact mul_inv_cancel b
  have hreindex_smul : ∀ (c : ℂˣ) (x : GL (Fin (t.n₁ + t.n₂)) ℂ),
      c • Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq) x =
        Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq) (c • x) := by
    intro c x; apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul]
    change (c : ℂ) * (x : Matrix (Fin (t.n₁ + t.n₂)) (Fin (t.n₁ + t.n₂)) ℂ) _ _ =
      ((c • x : GL (Fin (t.n₁ + t.n₂)) ℂ) :
        Matrix (Fin (t.n₁ + t.n₂)) (Fin (t.n₁ + t.n₂)) ℂ) _ _
    rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos t.n₁ with hn1_0 | hn1_pos <;>
    rcases Nat.eq_zero_or_pos t.n₂ with hn2_0 | hn2_pos
  · refine ⟨1, ?_⟩
    have h0 : n = 0 := by have := t.sum_eq; omega
    subst h0; exact Units.ext <| Matrix.ext fun i ↦ Fin.elim0 i
  · rcases hb_sq hn2_pos with rfl | rfl
    · refine ⟨-1, ?_⟩
      rw [units_map_intCast_neg_one, hreindex_smul, ← hs_eq]; congr 1
      rw [endoscopicSignMatrix_eq_blockDiagGL, ← blockDiagGL_smul]
      congr 1; refine Prod.ext (Units.ext <| Matrix.ext fun i ↦ absurd i.isLt (by omega)) ?_
      simp [smul_smul]
    · refine ⟨1, ?_⟩
      rw [map_one, one_smul, ← hs_eq, endoscopicSignMatrix_eq_blockDiagGL]; congr 1; congr 1
      exact Prod.ext (Units.ext <| Matrix.ext fun i ↦ absurd i.isLt (by omega)) rfl
  · rcases ha_sq hn1_pos with rfl | rfl
    · refine ⟨1, ?_⟩
      rw [map_one, one_smul, ← hs_eq, endoscopicSignMatrix_eq_blockDiagGL]; congr 1; congr 1
      exact Prod.ext (one_smul ℂˣ 1)
        (Units.ext <| Matrix.ext fun i ↦ absurd i.isLt (by omega))
    · refine ⟨-1, ?_⟩
      rw [units_map_intCast_neg_one, hreindex_smul, ← hs_eq]; congr 1
      rw [endoscopicSignMatrix_eq_blockDiagGL, ← blockDiagGL_smul]
      congr 1; refine Prod.ext (by simp)
        (Units.ext <| Matrix.ext fun i ↦ absurd i.isLt (by omega))
  · have hab_ne : a ≠ b := by
      rintro rfl
      have hs_center : t.s = a • (1 : GL (Fin n) ℂ) := by
        rw [← hs_eq, blockDiagGL_smul ℂ t.n₁ t.n₂ a (1, 1),
          show ((1 : GL (Fin t.n₁) ℂ), (1 : GL (Fin t.n₂) ℂ)) = 1 from rfl,
          (blockDiagGL ℂ t.n₁ t.n₂).map_one, ← hreindex_smul, map_one]
      have htop : Subgroup.centralizer ({t.s} : Set (GL (Fin n) ℂ)) = ⊤ := by
        rw [Subgroup.eq_top_iff']; intro x; rw [Subgroup.mem_centralizer_iff]; rintro y rfl
        rw [hs_center, gl_mul_smul, gl_smul_mul, mul_one, one_mul]
      rw [t.centralizer_eq] at htop
      let E12 := elemTransvectionGL ℂ
        (fin_castAdd_ne_natAdd (⟨0, hn1_pos⟩ : Fin t.n₁) (⟨0, hn2_pos⟩ : Fin t.n₂))
      have hmem : Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq) E12 ∈
          ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)).toMonoidHom.comp
            (blockDiagGL ℂ t.n₁ t.n₂)).range := by rw [htop]; trivial
      obtain ⟨p, hp⟩ := hmem
      have hm := congrArg
        (fun x : GL (Fin (t.n₁ + t.n₂)) ℂ ↦
          (x : Matrix (Fin (t.n₁ + t.n₂)) (Fin (t.n₁ + t.n₂)) ℂ))
        ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr t.sum_eq)).injective hp)
      have h00 := congrFun (congrFun hm (Fin.castAdd t.n₂ ⟨0, hn1_pos⟩))
        (Fin.natAdd t.n₁ ⟨0, hn2_pos⟩)
      simp only [blockDiagGL_apply_castAdd_natAdd, E12, coe_elemTransvectionGL,
        Matrix.add_apply, Matrix.one_apply_ne (fin_castAdd_ne_natAdd _ _), zero_add,
        Matrix.single_apply_same] at h00
      norm_num at h00
    rcases ha_sq hn1_pos with rfl | rfl <;> rcases hb_sq hn2_pos with rfl | rfl
    · exact absurd rfl hab_ne
    · refine ⟨1, ?_⟩
      rw [map_one, one_smul, ← hs_eq, endoscopicSignMatrix_eq_blockDiagGL]; simp
    · refine ⟨-1, ?_⟩
      rw [units_map_intCast_neg_one, hreindex_smul, ← hs_eq]; congr 1
      rw [endoscopicSignMatrix_eq_blockDiagGL, ← blockDiagGL_smul]
      congr 1; refine Prod.ext (by simp) ?_; simp [smul_smul]
    · exact absurd rfl hab_ne

/-- Equivalence relation on `EllipticEndoscopicTriple n`: conjugacy in $\mathrm{GL}_n(\mathbb{C})$
up to central scalar multiplication by $\mathbb{C}^\times$. -/
def AreIsoEndoscopicTriples {n : ℕ} (t₁ t₂ : EllipticEndoscopicTriple n) : Prop :=
  ∃ (g : GL (Fin n) ℂ) (z : ℂˣ), g * t₁.s * g⁻¹ = z • t₂.s

/-- Defining characterization of `AreIsoEndoscopicTriples`. -/
@[simp, grind =]
theorem areIsoEndoscopicTriples_iff {n : ℕ} (t₁ t₂ : EllipticEndoscopicTriple n) :
    AreIsoEndoscopicTriples t₁ t₂ ↔
      ∃ (g : GL (Fin n) ℂ) (z : ℂˣ), g * t₁.s * g⁻¹ = z • t₂.s := by
  unfold AreIsoEndoscopicTriples; rfl

/-- Reflexivity of `AreIsoEndoscopicTriples`. -/
theorem AreIsoEndoscopicTriples.refl {n : ℕ} (t : EllipticEndoscopicTriple n) :
    AreIsoEndoscopicTriples t t :=
  ⟨1, 1, by simp⟩

/-- Symmetry of `AreIsoEndoscopicTriples`. -/
theorem AreIsoEndoscopicTriples.symm {n : ℕ} {t₁ t₂ : EllipticEndoscopicTriple n}
    (h : AreIsoEndoscopicTriples t₁ t₂) : AreIsoEndoscopicTriples t₂ t₁ := by
  obtain ⟨g, z, hgz⟩ := h
  refine ⟨g⁻¹, z⁻¹, ?_⟩
  have h1 : g⁻¹ * (g * t₁.s * g⁻¹) * g = g⁻¹ * (z • t₂.s) * g := by rw [hgz]
  have hL : g⁻¹ * (g * t₁.s * g⁻¹) * g = t₁.s := by group
  rw [hL, gl_mul_smul, gl_smul_mul] at h1
  calc g⁻¹ * t₂.s * (g⁻¹)⁻¹ = z⁻¹ • (z • (g⁻¹ * t₂.s * g)) := by
        rw [inv_inv, smul_smul, inv_mul_cancel, one_smul]
    _ = z⁻¹ • t₁.s := by rw [← h1]

/-- Transitivity of `AreIsoEndoscopicTriples`. -/
theorem AreIsoEndoscopicTriples.trans {n : ℕ} {t₁ t₂ t₃ : EllipticEndoscopicTriple n}
    (h₁₂ : AreIsoEndoscopicTriples t₁ t₂) (h₂₃ : AreIsoEndoscopicTriples t₂ t₃) :
    AreIsoEndoscopicTriples t₁ t₃ := by
  obtain ⟨g₁, z₁, hg₁⟩ := h₁₂
  obtain ⟨g₂, z₂, hg₂⟩ := h₂₃
  refine ⟨g₂ * g₁, z₁ * z₂, ?_⟩
  calc (g₂ * g₁) * t₁.s * (g₂ * g₁)⁻¹
      = g₂ * (g₁ * t₁.s * g₁⁻¹) * g₂⁻¹ := by group
    _ = z₁ • (g₂ * t₂.s * g₂⁻¹) := by rw [hg₁, gl_mul_smul, gl_smul_mul]
    _ = (z₁ * z₂) • t₃.s := by rw [hg₂, smul_smul]

/-- Setoid on `EllipticEndoscopicTriple n` induced by `AreIsoEndoscopicTriples`. -/
def areIsoEndoscopicTriplesSetoid (n : ℕ) : Setoid (EllipticEndoscopicTriple n) where
  r := AreIsoEndoscopicTriples
  iseqv :=
    ⟨AreIsoEndoscopicTriples.refl, AreIsoEndoscopicTriples.symm, AreIsoEndoscopicTriples.trans⟩

@[simp, grind =]
theorem areIsoEndoscopicTriplesSetoid_iff {n : ℕ} (t₁ t₂ : EllipticEndoscopicTriple n) :
    (areIsoEndoscopicTriplesSetoid n).r t₁ t₂ ↔ AreIsoEndoscopicTriples t₁ t₂ := by
  unfold areIsoEndoscopicTriplesSetoid; rfl

/-- Isomorphism classes of elliptic endoscopic triples for $U_{E/F}(n)$. -/
abbrev EllipticEndoscopicClass (n : ℕ) : Type :=
  Quotient (areIsoEndoscopicTriplesSetoid n)

/-- Exact unordered-pair characterization of `AreIsoEndoscopicTriples`: two elliptic endoscopic
triples are isomorphic if and only if their rank pairs agree up to swapping. -/
theorem areIsoEndoscopicTriples_iff_pair {n : ℕ} (t₁ t₂ : EllipticEndoscopicTriple n) :
    AreIsoEndoscopicTriples t₁ t₂ ↔
      (t₁.n₁ = t₂.n₁ ∧ t₁.n₂ = t₂.n₂) ∨ (t₁.n₁ = t₂.n₂ ∧ t₁.n₂ = t₂.n₁) := by
  obtain ⟨ε₁, hε₁⟩ := s_eq_pm_endoscopicSignMatrix t₁
  obtain ⟨ε₂, hε₂⟩ := s_eq_pm_endoscopicSignMatrix t₂
  let u₁ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom ε₁
  let u₂ : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom ε₂
  have hu1_sq : u₁ ^ 2 = 1 := by
    rw [← map_pow]; rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp
  have hu2_sq : u₂ ^ 2 = 1 := by
    rw [← map_pow]; rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp
  constructor
  · rintro ⟨g, z, hgz⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; have := t₁.sum_eq; have := t₂.sum_eq; omega
    · have hs1_sq : t₁.s * t₁.s = 1 := by
        rw [hε₁, gl_smul_mul_smul, ← sq u₁, hu1_sq, one_smul, ← map_mul,
          endoscopicSignMatrix_mul_self, map_one]
      have hs2_sq : t₂.s * t₂.s = 1 := by
        rw [hε₂, gl_smul_mul_smul, ← sq u₂, hu2_sq, one_smul, ← map_mul,
          endoscopicSignMatrix_mul_self, map_one]
      have hsq_eq : (1 : GL (Fin n) ℂ) = (z ^ 2) • (1 : GL (Fin n) ℂ) := by
        calc (1 : GL (Fin n) ℂ) = g * (t₁.s * t₁.s) * g⁻¹ := by rw [hs1_sq]; group
          _ = (g * t₁.s * g⁻¹) * (g * t₁.s * g⁻¹) := by group
          _ = (z ^ 2) • 1 := by rw [hgz, gl_smul_mul_smul, sq, hs2_sq]
      have hm_sq := congrArg (fun x : GL (Fin n) ℂ ↦ (x : Matrix (Fin n) (Fin n) ℂ)) hsq_eq
      have hz00 := congrFun (congrFun hm_sq ⟨0, hn⟩) ⟨0, hn⟩
      rw [Units.val_one, Matrix.one_apply_eq, gl_smul_one_apply, ite_eq_left rfl] at hz00
      have hz_sq : z ^ 2 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz00.symm)
      let η : ℂˣ := u₁⁻¹ * z * u₂
      have hη_pm : η = 1 ∨ η = -1 := (units_sq_eq_one_iff η).mp (by
        calc η ^ 2 = (u₁⁻¹) ^ 2 * z ^ 2 * u₂ ^ 2 := by simp only [η, mul_pow]
          _ = 1 := by rw [inv_pow, hu1_sq, hz_sq, hu2_sq]; norm_num)
      have hconj_std : g * Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
            (endoscopicSignMatrix t₁.n₁ t₁.n₂) * g⁻¹ =
          η • Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₂.sum_eq)
            (endoscopicSignMatrix t₂.n₁ t₂.n₂) := by
        have h1 : u₁ • (g * Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
              (endoscopicSignMatrix t₁.n₁ t₁.n₂) * g⁻¹) =
            (z * u₂) • Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₂.sum_eq)
              (endoscopicSignMatrix t₂.n₁ t₂.n₂) := by
          rw [← gl_smul_mul, ← gl_mul_smul, ← hε₁, hgz, hε₂, smul_smul]
        calc g * _ * g⁻¹ = u₁⁻¹ • (u₁ • (g * _ * g⁻¹)) := by
              rw [smul_smul, inv_mul_cancel, one_smul]
          _ = η • _ := by
              rw [h1, smul_smul]; congr 1
              exact (mul_assoc _ _ _).symm
      have htr : ((g * Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
            (endoscopicSignMatrix t₁.n₁ t₁.n₂) * g⁻¹ : GL (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ).trace =
          ((η • Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₂.sum_eq)
            (endoscopicSignMatrix t₂.n₁ t₂.n₂) : GL (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ).trace := by
        exact congrArg (fun M : GL (Fin n) ℂ ↦ (M : Matrix (Fin n) (Fin n) ℂ).trace) hconj_std
      rw [trace_conj_gl, trace_reindex_finCongr, trace_endoscopicSignMatrix,
        Units.val_smul, Units.smul_def, Matrix.trace_smul, smul_eq_mul, trace_reindex_finCongr,
        trace_endoscopicSignMatrix] at htr
      have hsum : (t₁.n₁ : ℂ) + (t₁.n₂ : ℂ) = (t₂.n₁ : ℂ) + (t₂.n₂ : ℂ) := by
        exact_mod_cast t₁.sum_eq.trans t₂.sum_eq.symm
      rcases hη_pm with hη | hη
      · left; simp only [hη, Units.val_one, one_mul] at htr
        have h1c : (t₁.n₁ : ℂ) = t₂.n₁ := by linear_combination (hsum + htr) / 2
        have h2c : (t₁.n₂ : ℂ) = t₂.n₂ := by linear_combination (hsum - htr) / 2
        exact ⟨Nat.cast_injective h1c, Nat.cast_injective h2c⟩
      · right; simp only [hη, Units.val_neg, Units.val_one, neg_one_mul, neg_sub] at htr
        have h1c : (t₁.n₁ : ℂ) = t₂.n₂ := by linear_combination (hsum + htr) / 2
        have h2c : (t₁.n₂ : ℂ) = t₂.n₁ := by linear_combination (hsum - htr) / 2
        exact ⟨Nat.cast_injective h1c, Nat.cast_injective h2c⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨1, u₁ * u₂⁻¹, ?_⟩
      have hre : Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
            (endoscopicSignMatrix t₁.n₁ t₁.n₂) =
          Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₂.sum_eq)
            (endoscopicSignMatrix t₂.n₁ t₂.n₂) := by
        rcases t₁ with ⟨a₁, a₂, ha, _, _, _, _, _, _⟩
        rcases t₂ with ⟨b₁, b₂, hb, _, _, _, _, _, _⟩
        dsimp at h1 h2; subst h1; subst h2; rfl
      rw [one_mul, inv_one, mul_one, hε₁, hε₂, hre, smul_smul, mul_assoc, inv_mul_cancel, mul_one]
    · let w : GL (Fin n) ℂ :=
        Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq) (blockSwapGL ℂ t₁.n₁ t₁.n₂)
      refine ⟨w, -(u₁ * u₂⁻¹), ?_⟩
      have hsw : w * Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
            (endoscopicSignMatrix t₁.n₁ t₁.n₂) * w⁻¹ =
          (-1 : ℂˣ) • Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₂.sum_eq)
            (endoscopicSignMatrix t₂.n₁ t₂.n₂) := by
        have h1' : w * Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
              (endoscopicSignMatrix t₁.n₁ t₁.n₂) * w⁻¹ =
            Matrix.GeneralLinearGroup.reindex ℂ (finCongr t₁.sum_eq)
              (blockSwapGL ℂ t₁.n₁ t₁.n₂ * endoscopicSignMatrix t₁.n₁ t₁.n₂ *
                (blockSwapGL ℂ t₁.n₁ t₁.n₂)⁻¹) := by
          dsimp only [w]; rw [← map_inv, ← map_mul, ← map_mul]
        rw [h1', blockSwapGL_conj_endoscopicSignMatrix]
        apply Matrix.GeneralLinearGroup.ext; intro i j
        rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul]
        change ((-1 : ℂˣ) • Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_comm t₁.n₂ t₁.n₁))
            (endoscopicSignMatrix t₁.n₂ t₁.n₁) : Matrix _ _ ℂ)
            ((finCongr t₁.sum_eq).symm i) ((finCongr t₁.sum_eq).symm j) =
          ((-1 : ℂˣ) : ℂ) * (endoscopicSignMatrix t₂.n₁ t₂.n₂ : Matrix _ _ ℂ)
            ((finCongr t₂.sum_eq).symm i) ((finCongr t₂.sum_eq).symm j)
        rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul]
        congr 1
        change (endoscopicSignMatrix t₁.n₂ t₁.n₁ : Matrix _ _ ℂ)
            ((finCongr (add_comm t₁.n₂ t₁.n₁)).symm ((finCongr t₁.sum_eq).symm i))
            ((finCongr (add_comm t₁.n₂ t₁.n₁)).symm ((finCongr t₁.sum_eq).symm j)) =
          (endoscopicSignMatrix t₂.n₁ t₂.n₂ : Matrix _ _ ℂ)
            ((finCongr t₂.sum_eq).symm i) ((finCongr t₂.sum_eq).symm j)
        rcases t₁ with ⟨a₁, a₂, ha, _, _, _, _, _, _⟩
        rcases t₂ with ⟨b₁, b₂, hb, _, _, _, _, _, _⟩
        dsimp at h1 h2; subst h1; subst h2
        congr 1
      rw [hε₁, gl_mul_smul, gl_smul_mul, hsw, hε₂, smul_smul, smul_smul]
      congr 1
      calc u₁ * -1 = -(u₁ * 1) := mul_neg _ _
        _ = -(u₁ * (u₂⁻¹ * u₂)) := by rw [inv_mul_cancel]
        _ = -(u₁ * u₂⁻¹) * u₂ := by rw [← mul_assoc, neg_mul]

/-- **Classification theorem for elliptic endoscopic triples**: isomorphism classes of
elliptic endoscopic data for $U_{E/F}(n)$ are in canonical bijection with unordered pairs
$\{n_1, n_2\}$ summing to $n$. -/
noncomputable def ellipticEndoscopicClassEquiv (n : ℕ) :
    EllipticEndoscopicClass n ≃ { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = n } where
  toFun := Quotient.lift
    (fun t ↦ ⟨(min t.n₁ t.n₂, max t.n₁ t.n₂), min_le_max, by
      have := t.sum_eq
      rcases le_total t.n₁ t.n₂ with h | h
      · simp [min_eq_left h, max_eq_right h, this]
      · simp [min_eq_right h, max_eq_left h]; omega⟩)
    fun t₁ t₂ h ↦ by
      ext
      · rcases (areIsoEndoscopicTriples_iff_pair t₁ t₂).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, h2, min_comm]
      · rcases (areIsoEndoscopicTriples_iff_pair t₁ t₂).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, h2, max_comm]
  invFun p := Quotient.mk _ (canonicalEllipticTriple p.1.1 p.1.2 p.2.2)
  left_inv q := by
    induction q using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      change AreIsoEndoscopicTriples (canonicalEllipticTriple _ _ _) t
      rw [areIsoEndoscopicTriples_iff_pair]
      rcases le_total t.n₁ t.n₂ with h | h
      · left; simp [canonicalEllipticTriple, min_eq_left h, max_eq_right h]
      · right; simp [canonicalEllipticTriple, min_eq_right h, max_eq_left h]
  right_inv p := by ext <;> [exact min_eq_left p.2.1; exact max_eq_right p.2.1]

@[simp, grind =]
theorem ellipticEndoscopicClassEquiv_apply {n : ℕ} (t : EllipticEndoscopicTriple n) :
    (ellipticEndoscopicClassEquiv n
        (Quotient.mk (areIsoEndoscopicTriplesSetoid n) t)).1 =
      (min t.n₁ t.n₂, max t.n₁ t.n₂) := by
  unfold ellipticEndoscopicClassEquiv
  rfl

@[simp, grind =]
theorem ellipticEndoscopicClassEquiv_symm_apply {n : ℕ}
    (p : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = n }) :
    (ellipticEndoscopicClassEquiv n).symm p =
      Quotient.mk (areIsoEndoscopicTriplesSetoid n)
        (canonicalEllipticTriple p.1.1 p.1.2 p.2.2) := by
  unfold ellipticEndoscopicClassEquiv
  rfl

/-- Endoscopic normalizer / automorphism subgroup $\mathrm{Aut}(H, s, \xi) \le
\mathrm{GL}_{n_1 + n_2}(\mathbb{C})$ consisting of elements conjugating $s_{n_1, n_2}$ to
$\varepsilon s_{n_1, n_2}$ for $\varepsilon \in \{\pm 1\}$. -/
def endoscopicAutSubgroup (n₁ n₂ : ℕ) : Subgroup (GL (Fin (n₁ + n₂)) ℂ) where
  carrier :=
    {g : GL (Fin (n₁ + n₂)) ℂ |
      ∃ ε : ℤˣ, g * endoscopicSignMatrix n₁ n₂ * g⁻¹ =
        Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂}
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨ε₁, h₁⟩ ⟨ε₂, h₂⟩
    refine ⟨ε₁ * ε₂, ?_⟩
    calc (a * b) * endoscopicSignMatrix n₁ n₂ * (a * b)⁻¹
        = a * (b * endoscopicSignMatrix n₁ n₂ * b⁻¹) * a⁻¹ := by group
      _ = Units.map (Int.castRingHom ℂ).toMonoidHom (ε₁ * ε₂) • endoscopicSignMatrix n₁ n₂ := by
          rw [h₂, gl_mul_smul, gl_smul_mul, h₁, smul_smul, map_mul, mul_comm]
  inv_mem' {a} := by
    rintro ⟨ε, h⟩
    refine ⟨ε⁻¹, ?_⟩
    have h1 : a⁻¹ * (a * endoscopicSignMatrix n₁ n₂ * a⁻¹) * a =
        a⁻¹ * (Units.map (Int.castRingHom ℂ).toMonoidHom ε •
          endoscopicSignMatrix n₁ n₂) * a := by rw [h]
    have hL : a⁻¹ * (a * endoscopicSignMatrix n₁ n₂ * a⁻¹) * a = endoscopicSignMatrix n₁ n₂ := by
      group
    rw [hL, gl_mul_smul, gl_smul_mul] at h1
    calc a⁻¹ * endoscopicSignMatrix n₁ n₂ * (a⁻¹)⁻¹
        = Units.map (Int.castRingHom ℂ).toMonoidHom ε⁻¹ •
            (Units.map (Int.castRingHom ℂ).toMonoidHom ε •
              (a⁻¹ * endoscopicSignMatrix n₁ n₂ * a)) := by
          rw [inv_inv, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      _ = Units.map (Int.castRingHom ℂ).toMonoidHom ε⁻¹ • endoscopicSignMatrix n₁ n₂ := by
          rw [← h1]

/-- Membership characterization for `endoscopicAutSubgroup`. -/
@[simp, grind =]
theorem mem_endoscopicAutSubgroup_iff (n₁ n₂ : ℕ) (g : GL (Fin (n₁ + n₂)) ℂ) :
    g ∈ endoscopicAutSubgroup n₁ n₂ ↔
      ∃ ε : ℤˣ, g * endoscopicSignMatrix n₁ n₂ * g⁻¹ =
        Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ := by
  unfold endoscopicAutSubgroup; rfl

/-- The dual centralizer `(blockDiagGL ℂ n₁ n₂).range` is a subgroup of
`endoscopicAutSubgroup n₁ n₂`. -/
theorem blockDiagGL_range_le_endoscopicAutSubgroup (n₁ n₂ : ℕ) :
    (blockDiagGL ℂ n₁ n₂).range ≤ endoscopicAutSubgroup n₁ n₂ := by
  intro g hg
  rw [mem_endoscopicAutSubgroup_iff]
  refine ⟨1, ?_⟩
  rw [map_one, one_smul]
  have hcomm := (commute_endoscopicSignMatrix_iff_mem_range n₁ n₂ g).mpr hg
  calc g * endoscopicSignMatrix n₁ n₂ * g⁻¹
      = (endoscopicSignMatrix n₁ n₂ * g) * g⁻¹ := by rw [hcomm]
    _ = endoscopicSignMatrix n₁ n₂ := by group

/-- Inner subgroup
$\widehat{H} = \mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})$ viewed as a
subgroup of `endoscopicAutSubgroup n₁ n₂`. -/
def endoscopicInnerSubgroup (n₁ n₂ : ℕ) : Subgroup (endoscopicAutSubgroup n₁ n₂) :=
  (blockDiagGL ℂ n₁ n₂).range.subgroupOf (endoscopicAutSubgroup n₁ n₂)

/-- Definitional unfolding of `endoscopicInnerSubgroup`. -/
theorem endoscopicInnerSubgroup_def (n₁ n₂ : ℕ) :
    endoscopicInnerSubgroup n₁ n₂ =
      (blockDiagGL ℂ n₁ n₂).range.subgroupOf (endoscopicAutSubgroup n₁ n₂) := by
  unfold endoscopicInnerSubgroup; rfl

/-- Characterization of membership in `endoscopicInnerSubgroup n₁ n₂`. -/
@[simp, grind =]
theorem mem_endoscopicInnerSubgroup_iff (n₁ n₂ : ℕ) (g : endoscopicAutSubgroup n₁ n₂) :
    g ∈ endoscopicInnerSubgroup n₁ n₂ ↔
      (g : GL (Fin (n₁ + n₂)) ℂ) ∈ (blockDiagGL ℂ n₁ n₂).range := by
  rw [endoscopicInnerSubgroup_def, Subgroup.mem_subgroupOf]

private lemma units_int_smul_sign_eq_iff {n₁ n₂ : ℕ} (hpos : 0 < n₁ + n₂) {ε₁ ε₂ : ℤˣ}
    (h : Units.map (Int.castRingHom ℂ).toMonoidHom ε₁ • endoscopicSignMatrix n₁ n₂ =
      Units.map (Int.castRingHom ℂ).toMonoidHom ε₂ • endoscopicSignMatrix n₁ n₂) :
    ε₁ = ε₂ := by
  have hm := congrArg
    (fun x : GL (Fin (n₁ + n₂)) ℂ ↦ (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)) h
  have h00 := congrFun (congrFun hm ⟨0, hpos⟩) ⟨0, hpos⟩
  rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul,
    Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul] at h00
  have hs00 : (endoscopicSignMatrix n₁ n₂ :
      Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) ⟨0, hpos⟩ ⟨0, hpos⟩ ≠ 0 := by
    rw [endoscopicSignMatrix_def, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
    exact Units.ne_zero _
  have hu := mul_right_cancel₀ hs00 h00
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · rfl
  · exfalso
    rw [map_one, Units.val_one, units_map_intCast_neg_one, Units.val_neg, Units.val_one] at hu
    norm_num at hu
  · exfalso
    rw [map_one, Units.val_one, units_map_intCast_neg_one, Units.val_neg, Units.val_one] at hu
    norm_num at hu
  · rfl

private noncomputable def endoscopicSignChar (n₁ n₂ : ℕ) :
    endoscopicAutSubgroup n₁ n₂ →* ℤˣ where
  toFun g := by
    classical
    exact if h0 : n₁ + n₂ = 0 then 1
      else Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ g.1).mp g.2)
  map_one' := by
    classical
    by_cases h0 : n₁ + n₂ = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      let ε := Classical.choose
        ((mem_endoscopicAutSubgroup_iff n₁ n₂ (1 : endoscopicAutSubgroup n₁ n₂).1).mp
          (1 : endoscopicAutSubgroup n₁ n₂).2)
      have hspec : (1 : GL (Fin (n₁ + n₂)) ℂ) * endoscopicSignMatrix n₁ n₂ * 1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ :=
        Classical.choose_spec
          ((mem_endoscopicAutSubgroup_iff n₁ n₂ (1 : endoscopicAutSubgroup n₁ n₂).1).mp
            (1 : endoscopicAutSubgroup n₁ n₂).2)
      have h1 : Units.map (Int.castRingHom ℂ).toMonoidHom (1 : ℤˣ) • endoscopicSignMatrix n₁ n₂ =
          Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ := by
        simpa using hspec
      exact (units_int_smul_sign_eq_iff (Nat.pos_of_ne_zero h0) h1).symm
  map_mul' a b := by
    classical
    by_cases h0 : n₁ + n₂ = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      let εa := Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ a.1).mp a.2)
      let εb := Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ b.1).mp b.2)
      let εab := Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ (a * b).1).mp (a * b).2)
      have ha : a.1 * endoscopicSignMatrix n₁ n₂ * a.1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom εa • endoscopicSignMatrix n₁ n₂ :=
        Classical.choose_spec ((mem_endoscopicAutSubgroup_iff n₁ n₂ a.1).mp a.2)
      have hb : b.1 * endoscopicSignMatrix n₁ n₂ * b.1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom εb • endoscopicSignMatrix n₁ n₂ :=
        Classical.choose_spec ((mem_endoscopicAutSubgroup_iff n₁ n₂ b.1).mp b.2)
      have hab : (a * b).1 * endoscopicSignMatrix n₁ n₂ * (a * b).1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom εab • endoscopicSignMatrix n₁ n₂ :=
        Classical.choose_spec ((mem_endoscopicAutSubgroup_iff n₁ n₂ (a * b).1).mp (a * b).2)
      have hmul : (a * b).1 * endoscopicSignMatrix n₁ n₂ * (a * b).1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom (εa * εb) • endoscopicSignMatrix n₁ n₂ := by
        calc (a * b).1 * endoscopicSignMatrix n₁ n₂ * (a * b).1⁻¹
            = a.1 * (b.1 * endoscopicSignMatrix n₁ n₂ * b.1⁻¹) * a.1⁻¹ := by
              simp [Subgroup.coe_mul, mul_assoc]
          _ = Units.map (Int.castRingHom ℂ).toMonoidHom (εa * εb) • endoscopicSignMatrix n₁ n₂ := by
              rw [hb, gl_mul_smul, gl_smul_mul, ha, smul_smul, map_mul, mul_comm]
      exact units_int_smul_sign_eq_iff (Nat.pos_of_ne_zero h0) (hab.symm.trans hmul)

private lemma endoscopicSignChar_ker_eq (n₁ n₂ : ℕ) :
    (endoscopicSignChar n₁ n₂).ker = endoscopicInnerSubgroup n₁ n₂ := by
  ext g
  rw [MonoidHom.mem_ker, endoscopicInnerSubgroup, Subgroup.mem_subgroupOf]
  classical
  by_cases h0 : n₁ + n₂ = 0
  · have h1 : n₁ = 0 := by omega
    have h2 : n₂ = 0 := by omega
    subst h1; subst h2
    simp only [endoscopicSignChar, h0, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, true_iff]
    exact ⟨1, Units.ext <| Matrix.ext fun i ↦ Fin.elim0 i⟩
  · simp only [endoscopicSignChar, h0, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk]
    let ε := Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ g.1).mp g.2)
    have hg : g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ =
        Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ :=
      Classical.choose_spec ((mem_endoscopicAutSubgroup_iff n₁ n₂ g.1).mp g.2)
    constructor
    · intro hker
      change ε = 1 at hker
      rw [hker, map_one, one_smul] at hg
      rw [← commute_endoscopicSignMatrix_iff_mem_range]
      calc g.1 * endoscopicSignMatrix n₁ n₂
          = (g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹) * g.1 := by group
        _ = endoscopicSignMatrix n₁ n₂ * g.1 := by rw [hg]
    · intro hmem
      have hcomm := (commute_endoscopicSignMatrix_iff_mem_range n₁ n₂ g.1).mpr hmem
      have h1 : Units.map (Int.castRingHom ℂ).toMonoidHom (1 : ℤˣ) • endoscopicSignMatrix n₁ n₂ =
          Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ := by
        rw [map_one, one_smul, ← hg]
        calc endoscopicSignMatrix n₁ n₂ = (endoscopicSignMatrix n₁ n₂ * g.1) * g.1⁻¹ := by group
          _ = g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ := by rw [hcomm]
      exact (units_int_smul_sign_eq_iff (Nat.pos_of_ne_zero h0) h1).symm

/-- `endoscopicInnerSubgroup n₁ n₂` is a normal subgroup of `endoscopicAutSubgroup n₁ n₂`. -/
instance instNormalEndoscopicInnerSubgroup (n₁ n₂ : ℕ) :
    (endoscopicInnerSubgroup n₁ n₂).Normal := by
  rw [← endoscopicSignChar_ker_eq n₁ n₂]; infer_instance

/-- Outer automorphism group $\mathrm{Out}(H, s, \xi) = \mathrm{Aut}(H, s, \xi) / \widehat{H}$. -/
abbrev EndoscopicOut (n₁ n₂ : ℕ) : Type :=
  endoscopicAutSubgroup n₁ n₂ ⧸ endoscopicInnerSubgroup n₁ n₂

private def intUnitsMulEquivZModTwo : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  invFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv x := by
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      exact this _
    rcases hx with h | h
    · simp only [h, ↓reduceIte]; exact congrArg Multiplicative.ofAdd h.symm
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h, h10, ↓reduceIte]; exact congrArg Multiplicative.ofAdd h.symm
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [mul_neg, neg_mul, neg_neg, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)

/-- **Trivial outer automorphism group** when $n_1 \ne n_2$ or $n_1 = n_2 = 0$:
`EndoscopicOut n₁ n₂` is isomorphic to `Unit`. -/
noncomputable def unitaryEndoscopicOutTrivialEquiv {n₁ n₂ : ℕ}
    (h : n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) :
    EndoscopicOut n₁ n₂ ≃* Unit := by
  have hker_top : endoscopicInnerSubgroup n₁ n₂ = ⊤ := by
    rw [← endoscopicSignChar_ker_eq n₁ n₂, Subgroup.eq_top_iff']
    intro g; rw [MonoidHom.mem_ker]
    rcases h with hne | ⟨rfl, rfl⟩
    · have h0 : n₁ + n₂ ≠ 0 := by omega
      classical
      simp only [endoscopicSignChar, h0, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk]
      let ε := Classical.choose ((mem_endoscopicAutSubgroup_iff n₁ n₂ g.1).mp g.2)
      have hg : g.1 * endoscopicSignMatrix n₁ n₂ * g.1⁻¹ =
          Units.map (Int.castRingHom ℂ).toMonoidHom ε • endoscopicSignMatrix n₁ n₂ :=
        Classical.choose_spec ((mem_endoscopicAutSubgroup_iff n₁ n₂ g.1).mp g.2)
      rcases Int.units_eq_one_or ε with he | he
      · exact he
      · rw [he] at hg
        have htr := congrArg (fun M : GL (Fin (n₁ + n₂)) ℂ ↦
          (M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ).trace) hg
        rw [trace_conj_gl, trace_endoscopicSignMatrix, Units.val_smul, Units.smul_def,
          Matrix.trace_smul, smul_eq_mul, trace_endoscopicSignMatrix, units_map_intCast_neg_one,
          Units.val_neg, Units.val_one, neg_one_mul] at htr
        have hn : (n₁ : ℂ) = (n₂ : ℂ) := by linear_combination htr / 2
        exact absurd (Nat.cast_injective hn) hne
    · classical
      simp [endoscopicSignChar]
  refine
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 1
      left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        change (1 : EndoscopicOut n₁ n₂) = QuotientGroup.mk g
        rw [← QuotientGroup.mk_one, QuotientGroup.eq, inv_one, one_mul, hker_top]
        trivial
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Evaluation of `unitaryEndoscopicOutTrivialEquiv`. -/
@[simp, grind =]
theorem unitaryEndoscopicOutTrivialEquiv_apply {n₁ n₂ : ℕ}
    (h : n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) (q : EndoscopicOut n₁ n₂) :
    unitaryEndoscopicOutTrivialEquiv h q = () :=
  Subsingleton.elim _ _

/-- Inverse evaluation of `unitaryEndoscopicOutTrivialEquiv`. -/
@[simp, grind =]
theorem unitaryEndoscopicOutTrivialEquiv_symm_apply {n₁ n₂ : ℕ}
    (h : n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) (u : Unit) :
    (unitaryEndoscopicOutTrivialEquiv h).symm u = 1 := by
  rcases u with ⟨⟩; exact map_one _

/-- `EndoscopicOut n₁ n₂` is a subsingleton when $n_1 \ne n_2$ or $n_1 = n_2 = 0$. -/
theorem subsingleton_endoscopicOut {n₁ n₂ : ℕ} (h : n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) :
    Subsingleton (EndoscopicOut n₁ n₂) :=
  (unitaryEndoscopicOutTrivialEquiv h).toEquiv.subsingleton

/-- Cardinality of `EndoscopicOut n₁ n₂` is $1$ when $n_1 \ne n_2$ or $n_1 = n_2 = 0$. -/
theorem natCard_endoscopicOut_of_ne_or_zero {n₁ n₂ : ℕ} (h : n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) :
    Nat.card (EndoscopicOut n₁ n₂) = 1 := by
  have := subsingleton_endoscopicOut h; exact Nat.card_unique

/-- The Weyl block-swap matrix `blockSwapGL ℂ n n` lies in `endoscopicAutSubgroup n n`. -/
theorem blockSwapGL_mem_endoscopicAutSubgroup (n : ℕ) :
    blockSwapGL ℂ n n ∈ endoscopicAutSubgroup n n := by
  rw [mem_endoscopicAutSubgroup_iff]
  exact ⟨-1, by simp⟩

private lemma endoscopicSignChar_blockSwapGL (m : ℕ) (hm : 1 ≤ m) :
    endoscopicSignChar m m ⟨blockSwapGL ℂ m m, blockSwapGL_mem_endoscopicAutSubgroup m⟩ = -1 := by
  have h0 : m + m ≠ 0 := by omega
  classical
  simp only [endoscopicSignChar, h0, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk]
  let ε' := Classical.choose
    ((mem_endoscopicAutSubgroup_iff m m (blockSwapGL ℂ m m)).mp
      (blockSwapGL_mem_endoscopicAutSubgroup m))
  have hspec : blockSwapGL ℂ m m * endoscopicSignMatrix m m * (blockSwapGL ℂ m m)⁻¹ =
      Units.map (Int.castRingHom ℂ).toMonoidHom ε' • endoscopicSignMatrix m m :=
    Classical.choose_spec
      ((mem_endoscopicAutSubgroup_iff m m (blockSwapGL ℂ m m)).mp
        (blockSwapGL_mem_endoscopicAutSubgroup m))
  have h1 : Units.map (Int.castRingHom ℂ).toMonoidHom (-1 : ℤˣ) •
        endoscopicSignMatrix m m =
      Units.map (Int.castRingHom ℂ).toMonoidHom ε' • endoscopicSignMatrix m m := by
    simpa [blockSwapGL_conj_endoscopicSignMatrix_self, units_map_intCast_neg_one] using hspec
  exact (units_int_smul_sign_eq_iff (by omega : 0 < m + m) h1).symm

/-- **Order-two outer automorphism group** when $n_1 = n_2 \ge 1$:
$\mathrm{Out}(H, s, \xi) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def unitaryEndoscopicOutEquiv {n₁ n₂ : ℕ} (heq : n₁ = n₂) (hn : 1 ≤ n₁) :
    EndoscopicOut n₁ n₂ ≃* Multiplicative (ZMod 2) := by
  subst heq
  have hsurj : Function.Surjective (endoscopicSignChar n₁ n₁) := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨⟨blockSwapGL ℂ n₁ n₁, blockSwapGL_mem_endoscopicAutSubgroup n₁⟩,
        endoscopicSignChar_blockSwapGL n₁ hn⟩
  exact (QuotientGroup.quotientMulEquivOfEq (endoscopicSignChar_ker_eq n₁ n₁).symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective (endoscopicSignChar n₁ n₁) hsurj).trans
      intUnitsMulEquivZModTwo)

/-- Image of the Weyl block-swap coset under `unitaryEndoscopicOutEquiv` is the nontrivial
element of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[simp, grind =]
theorem unitaryEndoscopicOutEquiv_mk_blockSwapGL (m : ℕ) (hm : 1 ≤ m) :
    unitaryEndoscopicOutEquiv (rfl : m = m) hm
        (QuotientGroup.mk ⟨blockSwapGL ℂ m m, blockSwapGL_mem_endoscopicAutSubgroup m⟩) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
  change intUnitsMulEquivZModTwo
      (endoscopicSignChar m m ⟨blockSwapGL ℂ m m, blockSwapGL_mem_endoscopicAutSubgroup m⟩) = _
  rw [endoscopicSignChar_blockSwapGL m hm]
  simp [intUnitsMulEquivZModTwo]

/-- Inverse of `unitaryEndoscopicOutEquiv` sends `ofAdd 1` to the Weyl block-swap coset. -/
@[simp, grind =]
theorem unitaryEndoscopicOutEquiv_symm_ofAdd_one (m : ℕ) (hm : 1 ≤ m) :
    (unitaryEndoscopicOutEquiv (rfl : m = m) hm).symm (Multiplicative.ofAdd (1 : ZMod 2)) =
      QuotientGroup.mk ⟨blockSwapGL ℂ m m, blockSwapGL_mem_endoscopicAutSubgroup m⟩ := by
  rw [MulEquiv.symm_apply_eq, unitaryEndoscopicOutEquiv_mk_blockSwapGL]

/-- A coset `[g]` maps to `1` under `unitaryEndoscopicOutEquiv` iff `g` lies in `blockDiagGL`. -/
theorem unitaryEndoscopicOutEquiv_eq_one_iff {n₁ n₂ : ℕ} (heq : n₁ = n₂) (hn : 1 ≤ n₁)
    (g : endoscopicAutSubgroup n₁ n₂) :
    unitaryEndoscopicOutEquiv heq hn (QuotientGroup.mk g) = 1 ↔
      (g : GL (Fin (n₁ + n₂)) ℂ) ∈ (blockDiagGL ℂ n₁ n₂).range := by
  rw [map_eq_one_iff _ (unitaryEndoscopicOutEquiv heq hn).injective,
    QuotientGroup.eq_one_iff, mem_endoscopicInnerSubgroup_iff]

/-- Cardinality of `EndoscopicOut n₁ n₂` is $2$ when $n_1 = n_2 \ge 1$. -/
theorem natCard_endoscopicOut_of_eq_pos {n₁ n₂ : ℕ} (heq : n₁ = n₂) (hn : 1 ≤ n₁) :
    Nat.card (EndoscopicOut n₁ n₂) = 2 := by
  rw [Nat.card_congr (unitaryEndoscopicOutEquiv heq hn).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- Complete dichotomy for `EndoscopicOut n₁ n₂`. -/
theorem unitaryEndoscopicOut_dichotomy (n₁ n₂ : ℕ) :
    ((n₁ ≠ n₂ ∨ (n₁ = 0 ∧ n₂ = 0)) →
      Nonempty (EndoscopicOut n₁ n₂ ≃* Unit) ∧ Subsingleton (EndoscopicOut n₁ n₂) ∧
      Nat.card (EndoscopicOut n₁ n₂) = 1) ∧
    ((n₁ = n₂ ∧ 1 ≤ n₁) →
      Nonempty (EndoscopicOut n₁ n₂ ≃* Multiplicative (ZMod 2)) ∧
      Nat.card (EndoscopicOut n₁ n₂) = 2) :=
  ⟨fun h ↦ ⟨⟨unitaryEndoscopicOutTrivialEquiv h⟩, subsingleton_endoscopicOut h,
      natCard_endoscopicOut_of_ne_or_zero h⟩,
   fun ⟨h1, h2⟩ ↦ ⟨⟨unitaryEndoscopicOutEquiv h1 h2⟩, natCard_endoscopicOut_of_eq_pos h1 h2⟩⟩

/-! ### 5. Non-Vacuity Witnesses (`n = 2` with `n₁ = n₂ = 1` and `W = ℤ/4ℤ`) -/

private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : ℤˣ) else -1) =
          (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    simpa [toAdd_mul] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private def zmodFourToZModTwo : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if (Multiplicative.toAdd x).val % 2 = 0 then 0 else 1)
  map_one' := by decide
  map_mul' x y := by
    have h : ∀ a b : ZMod 4,
        (if (a + b).val % 2 = 0 then (0 : ZMod 2) else 1) =
          (if a.val % 2 = 0 then 0 else 1) + (if b.val % 2 = 0 then 0 else 1) := by decide
    simpa [toAdd_mul, ← ofAdd_add] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma mem_ker_zmodFour_iff (a : ZMod 4) :
    Multiplicative.ofAdd a ∈ (zmodTwoSignChar.comp zmodFourToZModTwo).ker ↔ a = 0 ∨ a = 2 := by
  have h : ∀ x : ZMod 4,
      (if (if x.val % 2 = 0 then (0 : ZMod 2) else 1) = 0 then (1 : ℤˣ) else -1) = 1 ↔
        x = 0 ∨ x = 2 := by decide
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  dsimp only [zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd, toAdd_ofAdd]
  exact h a

private noncomputable def zmodFourEndoscopicChar :
    (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ where
  toFun v := by classical exact if v.1 = 1 then 1 else -1
  map_one' := by classical simp
  map_mul' u v := by
    classical
    have hu : u.1 = 1 ∨ u.1 = Multiplicative.ofAdd (2 : ZMod 4) := by
      rcases (mem_ker_zmodFour_iff (Multiplicative.toAdd u.1)).mp (by simp [u.2]) with h0 | h2
      · left; exact congrArg Multiplicative.ofAdd h0
      · right; exact congrArg Multiplicative.ofAdd h2
    have hv : v.1 = 1 ∨ v.1 = Multiplicative.ofAdd (2 : ZMod 4) := by
      rcases (mem_ker_zmodFour_iff (Multiplicative.toAdd v.1)).mp (by simp [v.2]) with h0 | h2
      · left; exact congrArg Multiplicative.ofAdd h0
      · right; exact congrArg Multiplicative.ofAdd h2
    have hne : (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1 := fun h ↦ by
      have h' := congrArg Multiplicative.toAdd h; revert h'; decide
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · simp [Subgroup.coe_mul, hu1, hv1]
    · simp [Subgroup.coe_mul, hu1, hv2, hne]
    · simp [Subgroup.coe_mul, hu2, hv1, hne]
    · have hmul : (u * v).1 = 1 := by
        change u.1 * v.1 = 1
        rw [hu2, hv2, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (by decide : (2 : ZMod 4) + 2 = 0)
      simp [hmul, hu2, hv2, hne]

/-- **Concrete $n = 2$ and $W = \mathbb{Z}/4\mathbb{Z}$ witness**:
for $n_1 = n_2 = 1$ in $\mathrm{GL}_2(\mathbb{C})$, the outer automorphism group has order $2$,
the parity cocycle $u_0 \theta(u_0)$ equals $-I_2 \ne I_2$, and over $W = \mathbb{Z}/4\mathbb{Z}$
with $w_0^2 \ne 1$, the conjugate-symplectic character $\mu(w_0^2) = -1$ produces a valid
$L$-embedding into ${}^L U_{E/F}(2)$ whereas the trivial character fails the crossed-cocycle law. -/
theorem exists_nontrivial_u2_endoscopic_witness :
    Nat.card (EndoscopicOut 1 1) = 2 ∧
    endoscopicTwistingElement 1 1 *
        pinnedTheta (RingHom.id ℂ) 2 (endoscopicTwistingElement 1 1) ≠ 1 ∧
    Nat.card (EllipticEndoscopicClass 2) = 2 ∧
    ∃ (Γ W : Type) (_ : Group Γ) (_ : Group W)
      (χ : Γ →* ℤˣ) (π : W →* Γ) (w₀ : W) (hw₀ : χ (π w₀) ≠ 1)
      (μ : (χ.comp π).ker →* ℂˣ),
      w₀ ^ 2 ≠ 1 ∧
      SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction Γ χ 2) π
        (unitaryEndoscopicCocycle π χ 1 1 hw₀ μ μ) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction Γ χ 2) π
        (unitaryEndoscopicCocycle π χ 1 1 hw₀ 1 1) := by
  refine ⟨natCard_endoscopicOut_of_eq_pos rfl (le_refl 1), ?_, ?_, ?_⟩
  · intro h1
    rw [endoscopicTwistingElement_parity] at h1
    have hm1 := congrArg
      (fun x : GL (Fin (1 + 1)) ℂ ↦ (x : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)) h1
    have he00 := congrFun (congrFun hm1 0) 0
    have h0eq : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    rw [h0eq, blockDiagGL_apply_castAdd_castAdd, gl_smul_one_apply, ite_eq_left rfl,
      Units.val_one, Matrix.one_apply_eq] at he00
    norm_num at he00
  · let e : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = 2 } ≃ Fin 2 :=
      { toFun := fun p ↦ if p.1.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨(0, 2), by omega⟩ else ⟨(1, 1), by omega⟩
        left_inv := fun ⟨⟨a, b⟩, h1, h2⟩ ↦ by
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · have hb : b = 2 := by omega
            subst hb; rfl
          · have hb : b = 1 := by omega
            subst hb; simp
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Nat.card_congr ((ellipticEndoscopicClassEquiv 2).trans e), Nat.card_fin]
  · let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
    have hw₀ : zmodTwoSignChar (zmodFourToZModTwo w₀) ≠ 1 := by
      dsimp only [w₀, zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
      decide
    refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 4), inferInstance, inferInstance,
      zmodTwoSignChar, zmodFourToZModTwo, w₀, hw₀, zmodFourEndoscopicChar, ?_, ?_, ?_⟩
    · intro hsq; have h' := congrArg Multiplicative.toAdd hsq; revert h'; decide
    · change SemidirectProduct.IsCrossedCocycle
        (unitaryDualGaloisAction (Multiplicative (ZMod 2)) zmodTwoSignChar (1 + 1))
        zmodFourToZModTwo
        (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 1 1 hw₀
          zmodFourEndoscopicChar zmodFourEndoscopicChar)
      rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
      have hcond : (∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
            zmodFourEndoscopicChar
              ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
                w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
              (zmodFourEndoscopicChar v)⁻¹) ∧
          zmodFourEndoscopicChar
            ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩ = (-1 : ℂˣ) ^ 1 := by
        constructor
        · intro v
          have hcomm : w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹ =
            (v : Multiplicative (ZMod 4)) := by
            rw [mul_comm w₀ (v : Multiplicative (ZMod 4)), mul_assoc, mul_inv_cancel, mul_one]
          have hv : zmodFourEndoscopicChar v = 1 ∨ zmodFourEndoscopicChar v = -1 := by
            classical
            dsimp only [zmodFourEndoscopicChar, MonoidHom.coe_mk, OneHom.coe_mk]
            split_ifs <;> simp
          have hsub : (⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
              w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ :
              (zmodTwoSignChar.comp zmodFourToZModTwo).ker) = v := Subtype.ext hcomm
          rw [hsub]
          rcases hv with h1 | hm1
          · rw [h1, inv_one]
          · rw [hm1]; simp
        · have hw2 : w₀ ^ 2 ≠ 1 := fun hsq ↦ by
            have h' := congrArg Multiplicative.toAdd hsq; revert h'; decide
          classical
          simp [zmodFourEndoscopicChar, hw2]
      exact ⟨fun _ ↦ hcond, fun _ ↦ hcond⟩
    · change ¬ SemidirectProduct.IsCrossedCocycle
        (unitaryDualGaloisAction (Multiplicative (ZMod 2)) zmodTwoSignChar (1 + 1))
        zmodFourToZModTwo
        (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 1 1 hw₀ 1 1)
      rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
      intro h
      have hbad := (h.1 (le_refl 1)).2
      simp only [MonoidHom.one_apply, pow_one] at hbad
      have h' := congrArg Units.val hbad
      norm_num at h'

end ClassificationAndOut

end UnitaryEndoscopy
