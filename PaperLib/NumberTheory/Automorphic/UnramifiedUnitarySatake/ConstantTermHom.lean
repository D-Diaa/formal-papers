module

public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SphericalHeckeAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Iwasawa Coset Decomposition and the Cartier–Satake Constant-Term Homomorphism

Building on `PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SphericalHeckeAlgebra`,
this module constructs the algebraic Iwasawa coset equivalence and the Harish-Chandra / Cartier
normalized constant-term `R`-algebra homomorphism (Cartier, *Representations of `p`-adic groups:
a survey*, Proc. Sympos. Pure Math. 33.1, 1979, §§2.1–2.3; Goldberg, J. Reine Angew. Math. 448,
1994, §§2–3) on genuine Mathlib `Group`, `Subgroup`, `QuotientGroup`, `Finsupp`, and
`MonoidAlgebra` structures.

Given subgroups `K, M, N : Subgroup G` such that `M` normalizes `N`, `G = M * N * K`, and
`(M * N) ∩ K ⊆ M_K * N_K` (where `M_K = K.comap M.subtype` and `N_K = K.comap N.subtype`), we:
1. Construct the injective Iwasawa fiber embedding `iwasawaFiber K M N m : N ⧸ N_K → G ⧸ K`, the
   finitely supported pullback `orbitalFinsupp`, and the unipotent orbital sum `orbitalSum`,
   proving both left and right `M_K`-invariance (`orbitalSum_mul_left_of_mem`,
   `orbitalSum_mul_right_of_mem`).
2. Construct the explicit Iwasawa coset bijection
   `iwasawaEquiv : (M ⧸ M_K) × (N ⧸ N_K) ≃ G ⧸ K` and prove the Fubini / coset-translation
   convolution identity (`orbitalSum_mul`).
3. Assemble the unnormalized constant-term homomorphism `unnormalizedConstantTerm`, twist by any
   unramified half-modulus character `δ_half : M →* Rˣ` trivial on `M_K` to obtain the
   Cartier–Satake constant-term `R`-algebra homomorphism
   `satakeConstantTerm : SphericalHecke G K R →ₐ[R] SphericalHecke M M_K R`, and compose with
   `normalAlgEquiv` when `M_K` is normal in `M` (in particular for abelian Levi tori) to obtain
   the Laurent-valued Satake homomorphism `torusSatakeAlgHom`.
4. Instantiate the entire Iwasawa–Satake package unconditionally on general semidirect products
   `U ⋊[φ] T` and on the finite affine Borel group `AffineBorel n = Multiplicative (ZMod n) ⋊
   (ZMod n)ˣ`, computing explicit non-zero Satake evaluations on both scalar elements and the
   multi-coset unipotent indicator element (`affineBorelSatake_unipotentIndicator`).

## Main declarations

- `UnramifiedUnitarySatake.ConstantTermHom.leviCompact`,
  `UnramifiedUnitarySatake.ConstantTermHom.unipotentCompact`,
  `UnramifiedUnitarySatake.ConstantTermHom.iwasawaFiber`,
  `UnramifiedUnitarySatake.ConstantTermHom.orbitalFinsupp`,
  `UnramifiedUnitarySatake.ConstantTermHom.orbitalSum`
- `UnramifiedUnitarySatake.ConstantTermHom.conjUnipotentEquiv`,
  `UnramifiedUnitarySatake.ConstantTermHom.iwasawaEquiv`,
  `UnramifiedUnitarySatake.ConstantTermHom.orbitalSum_mul`
- `UnramifiedUnitarySatake.ConstantTermHom.unnormalizedConstantTerm`,
  `UnramifiedUnitarySatake.ConstantTermHom.satakeConstantTerm`,
  `UnramifiedUnitarySatake.ConstantTermHom.torusSatakeAlgHom`
- `UnramifiedUnitarySatake.ConstantTermHom.semidirectSubgroup`,
  `UnramifiedUnitarySatake.ConstantTermHom.AffineBorel`,
  `UnramifiedUnitarySatake.ConstantTermHom.affineBorelIwasawaEquiv`,
  `UnramifiedUnitarySatake.ConstantTermHom.affineBorelSatakeHom`,
  `UnramifiedUnitarySatake.ConstantTermHom.affineBorelUnipotentIndicator`,
  `UnramifiedUnitarySatake.ConstantTermHom.affineBorelSatake_unipotentIndicator`
-/

@[expose] public section

namespace UnramifiedUnitarySatake.ConstantTermHom

noncomputable section

open QuotientGroup
open UnramifiedUnitarySatake.SphericalHeckeAlgebra

/-! ### 1. Iwasawa Fibers, Unipotent Orbital Sums, and `M_K`-Bi-Invariance -/

section IwasawaOrbital

variable {G : Type*} [Group G] (K M N : Subgroup G) {R : Type*} [CommRing R]

/-- Induced compact subgroup `M_K = M ∩ K = K.subgroupOf M` (`K.comap M.subtype`) in `M`. -/
abbrev leviCompact : Subgroup M := K.subgroupOf M

/-- Induced compact subgroup `N_K = N ∩ K = K.subgroupOf N` (`K.comap N.subtype`) in `N`. -/
abbrev unipotentCompact : Subgroup N := K.subgroupOf N

/-- Fiber map `N ⧸ N_K → G ⧸ K` sending `⟦n⟧ ↦ ⟦(m : G) * (n : G)⟧` for a fixed `m : M`. -/
def iwasawaFiber (m : M) (nK : N ⧸ unipotentCompact K N) : G ⧸ K :=
  Quotient.liftOn' nK (fun n : N => QuotientGroup.mk ((m : G) * (n : G))) fun n₁ n₂ h => by
    apply QuotientGroup.eq.mpr
    have hn : n₁⁻¹ * n₂ ∈ unipotentCompact K N := QuotientGroup.leftRel_apply.mp h
    have hnK : (n₁ : G)⁻¹ * (n₂ : G) ∈ K := hn
    have hcalc : ((m : G) * (n₁ : G))⁻¹ * ((m : G) * (n₂ : G)) = (n₁ : G)⁻¹ * (n₂ : G) := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rwa [hcalc]

@[simp]
theorem iwasawaFiber_mk (m : M) (n : N) :
    iwasawaFiber K M N m (QuotientGroup.mk n) = QuotientGroup.mk ((m : G) * (n : G)) := rfl

/-- `iwasawaFiber K M N m` is unconditionally injective for every `m : M`. -/
theorem iwasawaFiber_injective (m : M) :
    Function.Injective (iwasawaFiber K M N m) := by
  intro x₁ x₂
  refine QuotientGroup.induction_on x₁ fun n₁ => ?_
  refine QuotientGroup.induction_on x₂ fun n₂ => ?_
  intro h
  rw [iwasawaFiber_mk, iwasawaFiber_mk, QuotientGroup.eq] at h
  have hcalc : ((m : G) * (n₁ : G))⁻¹ * ((m : G) * (n₂ : G)) = (n₁ : G)⁻¹ * (n₂ : G) := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [hcalc] at h
  exact QuotientGroup.eq.mpr h

/-- Finitely supported pullback of `f : SphericalHecke G K R` along `iwasawaFiber K M N m`. -/
def orbitalFinsupp (f : SphericalHecke G K R) (m : M) :
    (N ⧸ unipotentCompact K N) →₀ R :=
  f.toFinsupp.comapDomain (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn

@[simp]
theorem orbitalFinsupp_apply (f : SphericalHecke G K R) (m : M)
    (nK : N ⧸ unipotentCompact K N) :
    orbitalFinsupp K M N f m nK = f (iwasawaFiber K M N m nK) :=
  Finsupp.comapDomain_apply _ _ _ nK

/-- Raw unipotent orbital sum `∑_{nK ∈ N ⧸ N_K} f ⟦(m : G) * (n : G)⟧` at `m : M`. -/
def orbitalSum (f : SphericalHecke G K R) (m : M) : R :=
  (orbitalFinsupp K M N f m).sum fun _ r => r

@[simp]
theorem orbitalSum_zero (m : M) : orbitalSum K M N (0 : SphericalHecke G K R) m = 0 := by
  have h0 : orbitalFinsupp K M N (0 : SphericalHecke G K R) m = 0 := by
    ext nK
    rfl
  rw [orbitalSum, h0, Finsupp.sum_zero_index]

theorem orbitalSum_add (f₁ f₂ : SphericalHecke G K R) (m : M) :
    orbitalSum K M N (f₁ + f₂) m = orbitalSum K M N f₁ m + orbitalSum K M N f₂ m := by
  have hadd : orbitalFinsupp K M N (f₁ + f₂) m =
      orbitalFinsupp K M N f₁ m + orbitalFinsupp K M N f₂ m := by
    ext nK
    rw [Finsupp.add_apply, orbitalFinsupp_apply, orbitalFinsupp_apply, orbitalFinsupp_apply,
      SphericalHecke.add_apply]
  rw [orbitalSum, hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rfl

theorem orbitalSum_smul (r : R) (f : SphericalHecke G K R) (m : M) :
    orbitalSum K M N (r • f) m = r * orbitalSum K M N f m := by
  have hsmul : orbitalFinsupp K M N (r • f) m = r • orbitalFinsupp K M N f m := by
    ext nK
    rw [Finsupp.smul_apply, orbitalFinsupp_apply, orbitalFinsupp_apply,
      SphericalHecke.smul_apply, smul_eq_mul]
  rw [orbitalSum, hsmul, Finsupp.sum_smul_index' (fun _ => rfl), orbitalSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rfl

/-- Left `M_K`-invariance of `orbitalSum`: for `m₀ ∈ M_K`, `orbitalSum f (m₀ * m)` equals
`orbitalSum f m`. -/
theorem orbitalSum_mul_left_of_mem (f : SphericalHecke G K R) {m₀ : M}
    (hm₀ : m₀ ∈ leviCompact K M) (m : M) :
    orbitalSum K M N f (m₀ * m) = orbitalSum K M N f m := by
  have hfib : orbitalFinsupp K M N f (m₀ * m) = orbitalFinsupp K M N f m := by
    ext nK
    refine QuotientGroup.induction_on nK fun n => ?_
    simp only [orbitalFinsupp_apply, iwasawaFiber_mk, Subgroup.coe_mul, mul_assoc]
    exact f.apply_mk_mul_left_of_mem hm₀ ((m : G) * (n : G))
  rw [orbitalSum, hfib, orbitalSum]

variable {K M N}

/-- Conjugation by `m₀ ∈ M_K` defines a bijection on `N ⧸ N_K` when `M` normalizes `N`. -/
def conjUnipotentEquiv (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    {m₀ : M} (hm₀ : m₀ ∈ leviCompact K M) :
    N ⧸ unipotentCompact K N ≃ N ⧸ unipotentCompact K N where
  toFun := Quotient.map'
    (fun n : N => ⟨(m₀ : G) * (n : G) * (m₀ : G)⁻¹, hnorm m₀ m₀.2 n n.2⟩)
    fun n₁ n₂ h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      have hn : (n₁ : G)⁻¹ * (n₂ : G) ∈ K := h
      change ((m₀ : G) * (n₁ : G) * (m₀ : G)⁻¹)⁻¹ * ((m₀ : G) * (n₂ : G) * (m₀ : G)⁻¹) ∈ K
      have hcalc : ((m₀ : G) * (n₁ : G) * (m₀ : G)⁻¹)⁻¹ * ((m₀ : G) * (n₂ : G) * (m₀ : G)⁻¹) =
          (m₀ : G) * ((n₁ : G)⁻¹ * (n₂ : G)) * (m₀ : G)⁻¹ := by simp [mul_assoc]
      rw [hcalc]
      exact K.mul_mem (K.mul_mem hm₀ hn) (K.inv_mem hm₀)
  invFun := Quotient.map'
    (fun n : N => ⟨(m₀ : G)⁻¹ * (n : G) * (m₀ : G), by simpa using hnorm m₀⁻¹ m₀⁻¹.2 n n.2⟩)
    fun n₁ n₂ h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      have hn : (n₁ : G)⁻¹ * (n₂ : G) ∈ K := h
      change ((m₀ : G)⁻¹ * (n₁ : G) * (m₀ : G))⁻¹ * ((m₀ : G)⁻¹ * (n₂ : G) * (m₀ : G)) ∈ K
      have hcalc : ((m₀ : G)⁻¹ * (n₁ : G) * (m₀ : G))⁻¹ * ((m₀ : G)⁻¹ * (n₂ : G) * (m₀ : G)) =
          (m₀ : G)⁻¹ * ((n₁ : G)⁻¹ * (n₂ : G)) * (m₀ : G) := by simp [mul_assoc]
      rw [hcalc]
      exact K.mul_mem (K.mul_mem (K.inv_mem hm₀) hn) hm₀
  left_inv nK := QuotientGroup.induction_on nK fun n => by
    apply congrArg QuotientGroup.mk
    ext
    simp [mul_assoc]
  right_inv nK := QuotientGroup.induction_on nK fun n => by
    apply congrArg QuotientGroup.mk
    ext
    simp [mul_assoc]

/-- Right `M_K`-invariance of `orbitalSum` when `M` normalizes `N`. -/
theorem orbitalSum_mul_right_of_mem (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (f : SphericalHecke G K R) (m : M) {m₀ : M} (hm₀ : m₀ ∈ leviCompact K M) :
    orbitalSum K M N f (m * m₀) = orbitalSum K M N f m := by
  let e := conjUnipotentEquiv hnorm hm₀
  have hrel : orbitalFinsupp K M N f (m * m₀) =
      Finsupp.equivMapDomain e.symm (orbitalFinsupp K M N f m) := by
    ext nK
    refine QuotientGroup.induction_on nK fun n => ?_
    rw [Finsupp.equivMapDomain_symm_apply, orbitalFinsupp_apply, orbitalFinsupp_apply,
      iwasawaFiber_mk]
    let n' : N := ⟨(m₀ : G) * (n : G) * (m₀ : G)⁻¹, hnorm m₀ m₀.2 n n.2⟩
    have he : e (QuotientGroup.mk n) = QuotientGroup.mk n' := rfl
    rw [he, iwasawaFiber_mk]
    have hmul : ((m * m₀ : M) : G) * (n : G) =
        ((m : G) * (n' : G)) * (m₀ : G) := by simp [n', mul_assoc]
    have hm₀K : (m₀ : G) ∈ K := hm₀
    rw [hmul, f.apply_mk_mul_right_of_mem ((m : G) * (n' : G)) hm₀K]
  rw [orbitalSum, hrel, Finsupp.sum_equivMapDomain, orbitalSum]

/-- `orbitalSum f` depends only on the left coset `⟦m⟧ : M ⧸ M_K`. -/
theorem orbitalSum_eq_of_mk_eq (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (f : SphericalHecke G K R) {m₁ m₂ : M}
    (hm : (QuotientGroup.mk m₁ : M ⧸ leviCompact K M) = QuotientGroup.mk m₂) :
    orbitalSum K M N f m₁ = orbitalSum K M N f m₂ := by
  have hm₀ : m₁⁻¹ * m₂ ∈ leviCompact K M := QuotientGroup.eq.mp hm
  have hm₂ : m₂ = m₁ * (m₁⁻¹ * m₂) := (mul_inv_cancel_left m₁ m₂).symm
  rw [hm₂, orbitalSum_mul_right_of_mem hnorm f m₁ hm₀]

/-! ### 2. Iwasawa Coset Equivalence and Cartier–Satake Constant-Term Homomorphism -/

/-- Uniqueness of the Levi coset `⟦m⟧ : M ⧸ M_K` in `g = m * n * k`. -/
theorem mk_levi_eq_of_mk_mul_eq (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    {m₁ m₂ : M} {n₁ n₂ : N}
    (h : (QuotientGroup.mk ((m₁ : G) * (n₁ : G)) : G ⧸ K) =
      QuotientGroup.mk ((m₂ : G) * (n₂ : G))) :
    (QuotientGroup.mk m₁ : M ⧸ leviCompact K M) = QuotientGroup.mk m₂ := by
  apply QuotientGroup.eq.mpr
  have hk : ((m₁ : G) * (n₁ : G))⁻¹ * ((m₂ : G) * (n₂ : G)) ∈ K := QuotientGroup.eq.mp h
  let dm : M := m₁⁻¹ * m₂
  have hconj : (dm : G)⁻¹ * (n₁ : G)⁻¹ * (dm : G) ∈ N := by
    simpa using hnorm dm⁻¹ dm⁻¹.2 n₁⁻¹ n₁⁻¹.2
  have hn' : (dm : G)⁻¹ * (n₁ : G)⁻¹ * (dm : G) * (n₂ : G) ∈ N := N.mul_mem hconj n₂.2
  have hprod : (dm : G) * ((dm : G)⁻¹ * (n₁ : G)⁻¹ * (dm : G) * (n₂ : G)) =
      ((m₁ : G) * (n₁ : G))⁻¹ * ((m₂ : G) * (n₂ : G)) := by simp [dm, mul_assoc]
  rw [← hprod] at hk
  exact hinter dm.2 hn' hk

/-- Bijectivity of `(q, nK) ↦ iwasawaFiber q.out nK` from `(M ⧸ M_K) × (N ⧸ N_K)` to `G ⧸ K`. -/
theorem bijective_iwasawaMap (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K) :
    Function.Bijective
      (fun p : (M ⧸ leviCompact K M) × (N ⧸ unipotentCompact K N) =>
        iwasawaFiber K M N p.1.out p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q₁, nK₁⟩ ⟨q₂, nK₂⟩ h
    have hq : q₁ = q₂ := by
      have hq' : (QuotientGroup.mk q₁.out : M ⧸ leviCompact K M) = QuotientGroup.mk q₂.out := by
        revert h
        refine QuotientGroup.induction_on nK₁ fun n₁ => ?_
        refine QuotientGroup.induction_on nK₂ fun n₂ => ?_
        intro h'
        exact mk_levi_eq_of_mk_mul_eq hnorm hinter h'
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq'
    subst hq
    exact Prod.ext rfl (iwasawaFiber_injective K M N q₁.out h)
  · intro xK
    refine QuotientGroup.induction_on xK fun g => ?_
    rcases hdecomp g with ⟨m₀, hm₀, n₀, hn₀, k₀, hk₀, rfl⟩
    let m : M := ⟨m₀, hm₀⟩
    let n : N := ⟨n₀, hn₀⟩
    let q : M ⧸ leviCompact K M := QuotientGroup.mk m
    have hm_eq : (QuotientGroup.mk q.out : M ⧸ leviCompact K M) = QuotientGroup.mk m :=
      QuotientGroup.out_eq' q
    have hk_m : (q.out⁻¹ * m : M) ∈ leviCompact K M := QuotientGroup.eq.mp hm_eq
    let c : M := q.out⁻¹ * m
    let n' : N := ⟨(c : G) * (n : G) * (c : G)⁻¹, hnorm c c.2 n n.2⟩
    refine ⟨(q, QuotientGroup.mk n'), ?_⟩
    change iwasawaFiber K M N q.out (QuotientGroup.mk n') = QuotientGroup.mk (m₀ * n₀ * k₀)
    rw [iwasawaFiber_mk, QuotientGroup.mk_mul_of_mem (m₀ * n₀) hk₀]
    have hmul : (q.out : G) * (n' : G) = (m₀ * n₀) * (c : G)⁻¹ := by
      have hc : (q.out : G) * (c : G) = m₀ := mul_inv_cancel_left (q.out : G) m₀
      calc
        (q.out : G) * ((c : G) * n₀ * (c : G)⁻¹) =
            ((q.out : G) * (c : G)) * (n₀ * (c : G)⁻¹) := by simp [mul_assoc]
        _ = (m₀ * n₀) * (c : G)⁻¹ := by rw [hc, mul_assoc]
    have hc_inv : (c : G)⁻¹ ∈ K := K.inv_mem hk_m
    rw [hmul, QuotientGroup.mk_mul_of_mem (m₀ * n₀) hc_inv]

/-- **Iwasawa Coset Equivalence**: `(M ⧸ M_K) × (N ⧸ N_K) ≃ G ⧸ K` sending `(q, nK)` to
`iwasawaFiber K M N q.out nK`. -/
def iwasawaEquiv (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K) :
    (M ⧸ leviCompact K M) × (N ⧸ unipotentCompact K N) ≃ G ⧸ K :=
  Equiv.ofBijective _ (bijective_iwasawaMap hnorm hdecomp hinter)

@[simp]
theorem iwasawaEquiv_apply (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (q : M ⧸ leviCompact K M) (nK : N ⧸ unipotentCompact K N) :
    iwasawaEquiv hnorm hdecomp hinter (q, nK) = iwasawaFiber K M N q.out nK := rfl

/-- Value of `orbitalSum 1 m` equals `(1 : SphericalHecke M M_K R) ⟦m⟧`. -/
theorem orbitalSum_one (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (m : M) :
    orbitalSum K M N (1 : SphericalHecke G K R) m =
      (1 : SphericalHecke M (leviCompact K M) R) (QuotientGroup.mk m) := by
  classical
  let e1 : M ⧸ leviCompact K M := QuotientGroup.mk (1 : M)
  let em : M ⧸ leviCompact K M := QuotientGroup.mk m
  by_cases hm : m ∈ leviCompact K M
  · have hmK : (m : G) ∈ K := hm
    have hm1 : em = e1 := by
      apply QuotientGroup.eq.mpr
      simpa using hm
    have hfib : orbitalFinsupp K M N (1 : SphericalHecke G K R) m =
        Finsupp.single (QuotientGroup.mk (1 : N) : N ⧸ unipotentCompact K N) 1 := by
      ext nK
      refine QuotientGroup.induction_on nK fun n => ?_
      rw [orbitalFinsupp_apply, iwasawaFiber_mk]
      change Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) (1 : R)
          (QuotientGroup.mk ((m : G) * (n : G))) =
        Finsupp.single (QuotientGroup.mk (1 : N) : N ⧸ unipotentCompact K N) (1 : R)
          (QuotientGroup.mk n)
      have hiff : (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk ((m : G) * (n : G)) ↔
          (QuotientGroup.mk (1 : N) : N ⧸ unipotentCompact K N) = QuotientGroup.mk n := by
        rw [QuotientGroup.eq, QuotientGroup.eq, inv_one, one_mul, inv_one, one_mul]
        exact ⟨fun hmn => (K.mul_mem_cancel_left hmK).mp hmn, fun hn => K.mul_mem hmK hn⟩
      rw [Finsupp.single_apply, Finsupp.single_apply]
      simp only [hiff]
    rw [orbitalSum, hfib, Finsupp.sum_single_index rfl]
    change (1 : R) = Finsupp.single e1 (1 : R) em
    rw [hm1, Finsupp.single_eq_same]
  · have hm1 : em ≠ e1 := by
      intro heq
      have hmem : m⁻¹ * (1 : M) ∈ leviCompact K M := QuotientGroup.eq.mp heq
      rw [mul_one] at hmem
      exact hm ((leviCompact K M).inv_mem_iff.mp hmem)
    have hfib : orbitalFinsupp K M N (1 : SphericalHecke G K R) m = 0 := by
      ext nK
      refine QuotientGroup.induction_on nK fun n => ?_
      rw [orbitalFinsupp_apply, iwasawaFiber_mk, Finsupp.coe_zero, Pi.zero_apply]
      change Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) (1 : R)
          (QuotientGroup.mk ((m : G) * (n : G))) = 0
      have hne : (QuotientGroup.mk (1 : G) : G ⧸ K) ≠ QuotientGroup.mk ((m : G) * (n : G)) := by
        intro heq
        have hmn : (1 : G)⁻¹ * ((m : G) * (n : G)) ∈ K := QuotientGroup.eq.mp heq
        rw [inv_one, one_mul] at hmn
        exact hm (hinter m.2 n.2 hmn)
      simp [hne]
    rw [orbitalSum, hfib, Finsupp.sum_zero_index]
    change (0 : R) = Finsupp.single e1 (1 : R) em
    exact (Finsupp.single_eq_of_ne hm1).symm

/-- Underlying `Finsupp` of the unnormalized constant term on `M ⧸ M_K`, constructed via
`Finsupp.curry` along `iwasawaEquiv`. -/
def unnormalizedConstantTermFinsupp
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f : SphericalHecke G K R) : (M ⧸ leviCompact K M) →₀ R :=
  ((Finsupp.equivMapDomain (iwasawaEquiv hnorm hdecomp hinter).symm f.toFinsupp).curry).mapRange
    (fun h => h.sum fun _ r => r) (by exact Finsupp.sum_zero_index)

theorem unnormalizedConstantTermFinsupp_apply
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f : SphericalHecke G K R) (q : M ⧸ leviCompact K M) :
    unnormalizedConstantTermFinsupp hnorm hdecomp hinter f q = orbitalSum K M N f q.out := by
  unfold unnormalizedConstantTermFinsupp orbitalSum
  rw [Finsupp.mapRange_apply]
  have hcur : (Finsupp.equivMapDomain (iwasawaEquiv hnorm hdecomp hinter).symm f.toFinsupp).curry q
      = orbitalFinsupp K M N f q.out := by
    ext nK
    rw [Finsupp.curry_apply, Finsupp.equivMapDomain_symm_apply, orbitalFinsupp_apply,
      iwasawaEquiv_apply]
    rfl
  rw [hcur]

@[simp]
theorem unnormalizedConstantTermFinsupp_mk
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f : SphericalHecke G K R) (m : M) :
    unnormalizedConstantTermFinsupp hnorm hdecomp hinter f (QuotientGroup.mk m) =
      orbitalSum K M N f m := by
  rw [unnormalizedConstantTermFinsupp_apply]
  exact orbitalSum_eq_of_mk_eq hnorm f (QuotientGroup.out_eq' (QuotientGroup.mk m))

/-- Key Fubini / coset-translation identity along `iwasawaFiber m`. -/
theorem sum_comap_cosetTranslate_iwasawa (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (f₂ : SphericalHecke G K R) (m₁ m : M) (n₁ : N) :
    ((SphericalHecke.cosetTranslate f₂ (QuotientGroup.mk ((m₁ : G) * (n₁ : G)))).comapDomain
      (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn).sum (fun _ r => r) =
      orbitalSum K M N f₂ (m₁⁻¹ * m) := by
  let m₂ : M := m₁⁻¹ * m
  let c : N := ⟨(m₂ : G)⁻¹ * (n₁ : G)⁻¹ * (m₂ : G), by simpa using hnorm m₂⁻¹ m₂⁻¹.2 n₁⁻¹ n₁⁻¹.2⟩
  have hshift : (SphericalHecke.cosetTranslate f₂
        (QuotientGroup.mk ((m₁ : G) * (n₁ : G)))).comapDomain
      (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn =
      Finsupp.equivMapDomain (MulAction.toPerm c⁻¹) (orbitalFinsupp K M N f₂ m₂) := by
    ext nK
    refine QuotientGroup.induction_on nK fun n => ?_
    rw [Finsupp.comapDomain_apply, Finsupp.equivMapDomain_apply, MulAction.toPerm_symm_apply,
      inv_inv, iwasawaFiber_mk, SphericalHecke.cosetTranslate_mk_apply]
    have hcn : c • (QuotientGroup.mk n : N ⧸ unipotentCompact K N) = QuotientGroup.mk (c * n) :=
      rfl
    rw [hcn, orbitalFinsupp_apply, iwasawaFiber_mk]
    have hgrp : ((m₁ : G) * (n₁ : G))⁻¹ * ((m : G) * (n : G)) =
        (m₂ : G) * ((c * n : N) : G) := by simp [m₂, c, mul_assoc]
    rw [hgrp]
  rw [hshift, Finsupp.sum_equivMapDomain]
  rfl

/-- Multiplicativity of the unnormalized unipotent orbital sum under convolution. -/
theorem orbitalSum_mul (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f₁ f₂ : SphericalHecke G K R) (m : M) :
    orbitalSum K M N (f₁ * f₂) m =
      (unnormalizedConstantTermFinsupp hnorm hdecomp hinter f₁).sum (fun q c =>
        c * orbitalSum K M N f₂ (q.out⁻¹ * m)) := by
  let F : G ⧸ K → R := fun yK =>
    ((SphericalHecke.cosetTranslate f₂ yK).comapDomain (iwasawaFiber K M N m)
      (iwasawaFiber_injective K M N m).injOn).sum (fun _ r => r)
  have hlin : orbitalSum K M N (f₁ * f₂) m = f₁.toFinsupp.sum (fun yK r => r * F yK) := by
    let φ : ((G ⧸ K) →₀ R) →+ R :=
      { toFun := fun u =>
          (u.comapDomain (iwasawaFiber K M N m)
            (iwasawaFiber_injective K M N m).injOn).sum (fun _ r => r)
        map_zero' := by
          have hz : (0 : (G ⧸ K) →₀ R).comapDomain (iwasawaFiber K M N m)
              (iwasawaFiber_injective K M N m).injOn = 0 := by
            ext nK
            rfl
          rw [hz, Finsupp.sum_zero_index]
        map_add' := fun u₁ u₂ => by
          rw [Finsupp.comapDomain_add_of_injective (iwasawaFiber_injective K M N m),
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] }
    change φ (f₁ * f₂).toFinsupp = _
    rw [SphericalHecke.toFinsupp_mul, map_finsuppSum]
    refine Finsupp.sum_congr fun yK _ => ?_
    have hsm : ((f₁ yK • SphericalHecke.cosetTranslate f₂ yK).comapDomain
          (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn) =
        f₁ yK • ((SphericalHecke.cosetTranslate f₂ yK).comapDomain
          (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn) := by
      ext nK
      rw [Finsupp.smul_apply, Finsupp.comapDomain_apply, Finsupp.comapDomain_apply,
        Finsupp.smul_apply]
    change ((f₁ yK • SphericalHecke.cosetTranslate f₂ yK).comapDomain
        (iwasawaFiber K M N m) (iwasawaFiber_injective K M N m).injOn).sum (fun _ r => r) =
      f₁ yK * F yK
    rw [hsm, Finsupp.sum_smul_index' (fun _ => rfl)]
    dsimp only [F]
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun _ _ => ?_
    rfl
  rw [hlin]
  let e := iwasawaEquiv hnorm hdecomp hinter
  let g := Finsupp.equivMapDomain e.symm f₁.toFinsupp
  have hreidx : f₁.toFinsupp.sum (fun yK r => r * F yK) =
      g.sum (fun p r => r * F (e (p.1, p.2))) := by
    rw [Finsupp.sum_equivMapDomain]
    refine Finsupp.sum_congr fun yK _ => ?_
    change f₁ yK * F yK = f₁ yK * F (e (e.symm yK))
    rw [Equiv.apply_symm_apply]
  rw [hreidx, ← Finsupp.sum_curry_index (g := fun q nK r => r * F (e (q, nK)))]
  have hFe : ∀ (q : M ⧸ leviCompact K M) (nK : N ⧸ unipotentCompact K N),
      F (e (q, nK)) = orbitalSum K M N f₂ (q.out⁻¹ * m) := by
    intro q nK
    refine QuotientGroup.induction_on nK fun n => ?_
    exact sum_comap_cosetTranslate_iwasawa hnorm f₂ q.out m n
  unfold unnormalizedConstantTermFinsupp
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [Finsupp.sum_mul]
  refine Finsupp.sum_congr fun nK _ => ?_
  rw [hFe q nK]

/-- Bundled spherical Hecke element on `M` produced by `unnormalizedConstantTermFinsupp`. -/
def unnormalizedConstantTermFun
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f : SphericalHecke G K R) : SphericalHecke M (leviCompact K M) R where
  toFinsupp := unnormalizedConstantTermFinsupp hnorm hdecomp hinter f
  left_invariant' k hk x := by
    refine QuotientGroup.induction_on x fun m => ?_
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter f (QuotientGroup.mk (k * m)) =
      unnormalizedConstantTermFinsupp hnorm hdecomp hinter f (QuotientGroup.mk m)
    rw [unnormalizedConstantTermFinsupp_mk, unnormalizedConstantTermFinsupp_mk]
    exact orbitalSum_mul_left_of_mem K M N f hk m

/-- Unnormalized constant-term `R`-algebra homomorphism `ℋ_R(G, K) →ₐ[R] ℋ_R(M, M_K)`. -/
def unnormalizedConstantTerm
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K) :
    SphericalHecke G K R →ₐ[R] SphericalHecke M (leviCompact K M) R where
  toFun := unnormalizedConstantTermFun hnorm hdecomp hinter
  map_one' := by
    ext x
    refine QuotientGroup.induction_on x fun m => ?_
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter 1 (QuotientGroup.mk m) =
      (1 : SphericalHecke M (leviCompact K M) R) (QuotientGroup.mk m)
    rw [unnormalizedConstantTermFinsupp_mk]
    exact orbitalSum_one hinter m
  map_mul' f₁ f₂ := by
    ext x
    refine QuotientGroup.induction_on x fun m => ?_
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter (f₁ * f₂) (QuotientGroup.mk m) =
      (unnormalizedConstantTermFun hnorm hdecomp hinter f₁ *
        unnormalizedConstantTermFun hnorm hdecomp hinter f₂) (QuotientGroup.mk m)
    rw [unnormalizedConstantTermFinsupp_mk, orbitalSum_mul hnorm hdecomp hinter f₁ f₂ m,
      SphericalHecke.mul_apply_mk]
    refine Finsupp.sum_congr fun q _ => ?_
    have hcos : SphericalHecke.cosetTranslate
        (unnormalizedConstantTermFun hnorm hdecomp hinter f₂) q (QuotientGroup.mk m) =
        orbitalSum K M N f₂ (q.out⁻¹ * m) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [SphericalHecke.cosetTranslate_mk_apply]
      exact unnormalizedConstantTermFinsupp_mk hnorm hdecomp hinter f₂ (q.out⁻¹ * m)
    rw [hcos]
  map_zero' := by
    ext x
    refine QuotientGroup.induction_on x fun m => ?_
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter 0 (QuotientGroup.mk m) = 0
    rw [unnormalizedConstantTermFinsupp_mk, orbitalSum_zero]
  map_add' f₁ f₂ := by
    ext x
    refine QuotientGroup.induction_on x fun m => ?_
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter (f₁ + f₂) (QuotientGroup.mk m) =
      unnormalizedConstantTermFinsupp hnorm hdecomp hinter f₁ (QuotientGroup.mk m) +
        unnormalizedConstantTermFinsupp hnorm hdecomp hinter f₂ (QuotientGroup.mk m)
    rw [unnormalizedConstantTermFinsupp_mk, unnormalizedConstantTermFinsupp_mk,
      unnormalizedConstantTermFinsupp_mk, orbitalSum_add]
  commutes' r := by
    ext x
    refine QuotientGroup.induction_on x fun m => ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change unnormalizedConstantTermFinsupp hnorm hdecomp hinter (r • (1 : SphericalHecke G K R))
        (QuotientGroup.mk m) =
      (r • (1 : SphericalHecke M (leviCompact K M) R)) (QuotientGroup.mk m)
    rw [unnormalizedConstantTermFinsupp_mk, orbitalSum_smul, orbitalSum_one hinter m,
      SphericalHecke.smul_apply]

@[simp]
theorem unnormalizedConstantTerm_apply_mk
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (f : SphericalHecke G K R) (m : M) :
    unnormalizedConstantTerm hnorm hdecomp hinter f (QuotientGroup.mk m) =
      orbitalSum K M N f m :=
  unnormalizedConstantTermFinsupp_mk hnorm hdecomp hinter f m

/-- **Cartier–Harish-Chandra Satake Constant-Term Homomorphism** (Cartier 1979 §2.2): given an
Iwasawa triple `(K, M, N)` in `G` and an unramified half-modulus character `δ_half : M →* Rˣ`
trivial on `M_K = K.comap M.subtype`, `S(f)(⟦m⟧) = δ_half(m) * ∑_{nK ∈ N ⧸ N_K} f ⟦m * n⟧` is an
`R`-algebra homomorphism `SphericalHecke G K R →ₐ[R] SphericalHecke M M_K R`. -/
def satakeConstantTerm
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (δ_half : M →* Rˣ) (hδ : ∀ ⦃m : M⦄, m ∈ leviCompact K M → δ_half m = 1) :
    SphericalHecke G K R →ₐ[R] SphericalHecke M (leviCompact K M) R :=
  (charTwistAlgEquiv δ_half hδ).toAlgHom.comp (unnormalizedConstantTerm hnorm hdecomp hinter)

@[simp]
theorem satakeConstantTerm_apply_mk
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (δ_half : M →* Rˣ) (hδ : ∀ ⦃m : M⦄, m ∈ leviCompact K M → δ_half m = 1)
    (f : SphericalHecke G K R) (m : M) :
    satakeConstantTerm hnorm hdecomp hinter δ_half hδ f (QuotientGroup.mk m) =
      (δ_half m : R) * orbitalSum K M N f m := by
  change charTwistAlgEquiv δ_half hδ (unnormalizedConstantTerm hnorm hdecomp hinter f)
      (QuotientGroup.mk m) = (δ_half m : R) * orbitalSum K M N f m
  rw [charTwistAlgEquiv_apply_mk, unnormalizedConstantTerm_apply_mk]

/-- Whenever `M` is elementwise commutative, `M_K = leviCompact K M` is normal in `M`. -/
theorem normal_leviCompact_of_mul_comm (K M : Subgroup G)
    (hcomm : ∀ a b : M, a * b = b * a) :
    (leviCompact K M).Normal :=
  ⟨fun x hx y => by rwa [hcomm y x, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Laurent-valued Satake `R`-algebra homomorphism when `M_K` is normal in `M` (in particular
for every abelian Levi torus `M`). -/
def torusSatakeAlgHom [(leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, ∃ k ∈ K, g = m * n * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃n : G⦄, n ∈ N → m * n ∈ K → m ∈ K)
    (δ_half : M →* Rˣ) (hδ : ∀ ⦃m : M⦄, m ∈ leviCompact K M → δ_half m = 1) :
    SphericalHecke G K R →ₐ[R] MonoidAlgebra R (M ⧸ leviCompact K M) :=
  (normalAlgEquiv M (leviCompact K M) R).toAlgHom.comp
    (satakeConstantTerm hnorm hdecomp hinter δ_half hδ)

end IwasawaOrbital

/-! ### 3. Semidirect Product Iwasawa Package and Finite Affine Borel Witness over `ZMod n` -/

section SemidirectWitness

section GeneralSemidirect

variable {U T : Type*} [Group U] [Group T] (φ : T →* MulAut U)

/-- Subgroup `U_K ⋊ T_K ≤ U ⋊[φ] T` assembled from `U_K ≤ U` and `T_K ≤ T`. -/
def semidirectSubgroup (U_K : Subgroup U) (T_K : Subgroup T)
    (hstab : ∀ ⦃t : T⦄, t ∈ T_K → ∀ ⦃u : U⦄, u ∈ U_K → φ t u ∈ U_K) :
    Subgroup (U ⋊[φ] T) where
  carrier := {g | g.left ∈ U_K ∧ g.right ∈ T_K}
  one_mem' := ⟨U_K.one_mem, T_K.one_mem⟩
  mul_mem' {_ _} ha hb := ⟨U_K.mul_mem ha.1 (hstab ha.2 hb.1), T_K.mul_mem ha.2 hb.2⟩
  inv_mem' {_} ha := ⟨hstab (T_K.inv_mem ha.2) (U_K.inv_mem ha.1), T_K.inv_mem ha.2⟩

/-- In any semidirect product `U ⋊[φ] T`, `M = inr.range` normalizes `N = inl.range`. -/
theorem semidirect_hnorm :
    ∀ m ∈ (SemidirectProduct.inr : T →* U ⋊[φ] T).range,
      ∀ n ∈ (SemidirectProduct.inl : U →* U ⋊[φ] T).range, m * n * m⁻¹ ∈
        (SemidirectProduct.inl : U →* U ⋊[φ] T).range := by
  rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
  refine ⟨φ t u, ?_⟩
  ext
  · simp
  · simp

/-- Iwasawa factorization `U ⋊[φ] T = inr.range * inl.range * K` for any subgroup `K`. -/
theorem semidirect_hdecomp (K : Subgroup (U ⋊[φ] T)) :
    ∀ g : U ⋊[φ] T, ∃ m ∈ (SemidirectProduct.inr : T →* U ⋊[φ] T).range,
      ∃ n ∈ (SemidirectProduct.inl : U →* U ⋊[φ] T).range, ∃ k ∈ K, g = m * n * k := by
  intro g
  refine ⟨SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
    SemidirectProduct.inl (φ g.right⁻¹ g.left), ⟨φ g.right⁻¹ g.left, rfl⟩, 1, K.one_mem, ?_⟩
  ext
  · simp
  · simp

/-- Levi-compact intersection property for `semidirectSubgroup φ U_K T_K`. -/
theorem semidirect_hinter (U_K : Subgroup U) (T_K : Subgroup T)
    (hstab : ∀ ⦃t : T⦄, t ∈ T_K → ∀ ⦃u : U⦄, u ∈ U_K → φ t u ∈ U_K) :
    ∀ ⦃m : U ⋊[φ] T⦄, m ∈ (SemidirectProduct.inr : T →* U ⋊[φ] T).range →
      ∀ ⦃n : U ⋊[φ] T⦄, n ∈ (SemidirectProduct.inl : U →* U ⋊[φ] T).range →
        m * n ∈ semidirectSubgroup φ U_K T_K hstab →
          m ∈ semidirectSubgroup φ U_K T_K hstab := by
  rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ hmn
  refine ⟨U_K.one_mem, ?_⟩
  have hr : (SemidirectProduct.inr t * SemidirectProduct.inl u : U ⋊[φ] T).right ∈ T_K := hmn.2
  simpa using hr

end GeneralSemidirect

/-- Dilation action of `(ZMod n)ˣ` on `Multiplicative (ZMod n)`. -/
def affineMulAut (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun a :=
    { toFun := fun x => Multiplicative.ofAdd ((a : ZMod n) * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd ((↑a⁻¹ : ZMod n) * Multiplicative.toAdd x)
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc]
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by
    ext x
    simp
  map_mul' _ _ := by
    ext x
    simp [mul_assoc]

/-- Concrete finite affine Borel group `Multiplicative (ZMod n) ⋊ (ZMod n)ˣ`. -/
abbrev AffineBorel (n : ℕ) : Type :=
  Multiplicative (ZMod n) ⋊[affineMulAut n] (ZMod n)ˣ

/-- `AffineBorel n` is finite whenever `n ≠ 0`. -/
theorem finite_affineBorel (n : ℕ) [NeZero n] : Finite (AffineBorel n) :=
  Finite.of_equiv (Multiplicative (ZMod n) × (ZMod n)ˣ)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.left, g.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

attribute [local instance] finite_affineBorel

/-- Maximal torus `M ≤ AffineBorel n` embedded via `SemidirectProduct.inr`. -/
abbrev affineBorelLevi (n : ℕ) : Subgroup (AffineBorel n) :=
  (SemidirectProduct.inr : (ZMod n)ˣ →* AffineBorel n).range

/-- Unipotent radical `N ≤ AffineBorel n` embedded via `SemidirectProduct.inl`. -/
abbrev affineBorelUnipotent (n : ℕ) : Subgroup (AffineBorel n) :=
  (SemidirectProduct.inl : Multiplicative (ZMod n) →* AffineBorel n).range

/-- Compact subgroup `K = {1} × (ZMod n)ˣ` in `AffineBorel n`. -/
abbrev affineBorelCompact (n : ℕ) : Subgroup (AffineBorel n) :=
  semidirectSubgroup (affineMulAut n) ⊥ ⊤ (by
    intro t _ u hu
    rw [Subgroup.mem_bot] at hu ⊢
    subst hu
    exact map_one (affineMulAut n t))

/-- Explicit inhabited Iwasawa equivalence `(M ⧸ M_K) × (N ⧸ N_K) ≃ AffineBorel n ⧸ K`. -/
def affineBorelIwasawaEquiv (n : ℕ) :
    (affineBorelLevi n ⧸ leviCompact (affineBorelCompact n) (affineBorelLevi n)) ×
      (affineBorelUnipotent n ⧸ unipotentCompact (affineBorelCompact n) (affineBorelUnipotent n)) ≃
      AffineBorel n ⧸ affineBorelCompact n :=
  iwasawaEquiv
    (semidirect_hnorm (affineMulAut n))
    (semidirect_hdecomp (affineMulAut n) (affineBorelCompact n))
    (semidirect_hinter (affineMulAut n) ⊥ ⊤ _)

/-- Explicit Satake constant-term `R`-algebra homomorphism on `AffineBorel n`. -/
def affineBorelSatakeHom (n : ℕ) (R : Type*) [CommRing R] :
    SphericalHecke (AffineBorel n) (affineBorelCompact n) R →ₐ[R]
      SphericalHecke (affineBorelLevi n)
        (leviCompact (affineBorelCompact n) (affineBorelLevi n)) R :=
  satakeConstantTerm
    (semidirect_hnorm (affineMulAut n))
    (semidirect_hdecomp (affineMulAut n) (affineBorelCompact n))
    (semidirect_hinter (affineMulAut n) ⊥ ⊤ _)
    1 (fun _ _ => rfl)

/-- Non-vacuity evaluation of `affineBorelSatakeHom 3 ℤ` on `(2 : ℤ) • 1` at `⟦1⟧`. -/
theorem affineBorelWitness_eval :
    affineBorelSatakeHom 3 ℤ
      ((2 : ℤ) • (1 : SphericalHecke (AffineBorel 3) (affineBorelCompact 3) ℤ))
      (QuotientGroup.mk 1) = 2 := by
  rw [map_smul, map_one, SphericalHecke.smul_apply]
  let e1 : affineBorelLevi 3 ⧸ leviCompact (affineBorelCompact 3) (affineBorelLevi 3) :=
    QuotientGroup.mk (1 : affineBorelLevi 3)
  change (2 : ℤ) * Finsupp.single e1 (1 : ℤ) e1 = 2
  rw [Finsupp.single_eq_same, mul_one]

/-- Constant-`1` spherical Hecke indicator over all left cosets of `AffineBorel n ⧸ K` when
`n > 0` (`Fintype (ZMod n)` makes `AffineBorel n ⧸ K` finite!). -/
def affineBorelUnipotentIndicator (n : ℕ) [NeZero n] :
    SphericalHecke (AffineBorel n) (affineBorelCompact n) ℤ where
  toFinsupp := Finsupp.equivFunOnFinite.symm (fun _ => (1 : ℤ))
  left_invariant' _ _ _ := by simp

/-- Multi-coset orbital sum computation: on `AffineBorel 3` (`𝔽₃`), `affineBorelSatakeHom 3 ℤ`
evaluates `affineBorelUnipotentIndicator 3` at `⟦1⟧` to `3` (summing `1` over the `3` unipotent
cosets of `ZMod 3`). -/
theorem affineBorelSatake_unipotentIndicator :
    affineBorelSatakeHom 3 ℤ (affineBorelUnipotentIndicator 3) (QuotientGroup.mk 1) = 3 := by
  rw [affineBorelSatakeHom, satakeConstantTerm_apply_mk, MonoidHom.one_apply, Units.val_one,
    one_mul]
  unfold orbitalSum
  let eU : ZMod 3 ≃
      (affineBorelUnipotent 3 ⧸
        unipotentCompact (affineBorelCompact 3) (affineBorelUnipotent 3)) :=
    { toFun := fun z => QuotientGroup.mk
        ⟨SemidirectProduct.inl (Multiplicative.ofAdd z), ⟨Multiplicative.ofAdd z, rfl⟩⟩
      invFun := fun q => Quotient.liftOn' q (fun u => Multiplicative.toAdd u.1.left)
        (fun u₁ u₂ h => by
          have hk0 : u₁⁻¹ * u₂ ∈
              unipotentCompact (affineBorelCompact 3) (affineBorelUnipotent 3) :=
            QuotientGroup.leftRel_apply.mp h
          have hk : (u₁ : AffineBorel 3)⁻¹ * (u₂ : AffineBorel 3) ∈ affineBorelCompact 3 := hk0
          have hl : ((u₁ : AffineBorel 3)⁻¹ * (u₂ : AffineBorel 3)).left = 1 :=
            Subgroup.mem_bot.mp hk.1
          rcases u₁ with ⟨_, z₁, rfl⟩
          rcases u₂ with ⟨_, z₂, rfl⟩
          change ((SemidirectProduct.inl z₁ : AffineBorel 3)⁻¹ *
            SemidirectProduct.inl z₂).left = 1 at hl
          rw [← map_inv, ← map_mul, SemidirectProduct.left_inl, inv_mul_eq_one] at hl
          exact congrArg Multiplicative.toAdd hl)
      left_inv := fun z => rfl
      right_inv := fun q => QuotientGroup.induction_on q fun ⟨_, z, rfl⟩ => rfl }
  let orb := orbitalFinsupp (affineBorelCompact 3) (affineBorelLevi 3) (affineBorelUnipotent 3)
    (affineBorelUnipotentIndicator 3) 1
  have hsum : orb.sum (fun _ r => r) = (Finsupp.equivMapDomain eU.symm orb).sum (fun _ r => r) :=
    (Finsupp.sum_equivMapDomain eU.symm orb (fun _ r => r)).symm
  change orb.sum (fun _ r => r) = 3
  rw [hsum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hval : ∀ z : ZMod 3, (Finsupp.equivMapDomain eU.symm orb) z = 1 := by
    intro z
    rw [Finsupp.equivMapDomain_symm_apply, orbitalFinsupp_apply]
    change Finsupp.equivFunOnFinite.symm (fun _ => (1 : ℤ)) _ = 1
    simp
  have hsum1 : (∑ i : ZMod 3, (Finsupp.equivMapDomain eU.symm orb) i) =
      ∑ _ : ZMod 3, (1 : ℤ) := Finset.sum_congr rfl fun z _ => hval z
  change (∑ i : ZMod 3, (Finsupp.equivMapDomain eU.symm orb) i) = 3
  rw [hsum1]
  decide

end SemidirectWitness

end

end UnramifiedUnitarySatake.ConstantTermHom

end
