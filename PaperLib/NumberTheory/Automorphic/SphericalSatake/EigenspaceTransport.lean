/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import TauCeti.RepresentationTheory.Continuous.Transport

import Mathlib.Tactic.Ring

/-!
# Spherical Hecke Eigenspaces and Satake Parameter Transport

Building on `PaperLib.NumberTheory.Automorphic.AdelicSatake` and
`TauCeti.RepresentationTheory.Continuous.Transport`, this module defines the closed spherical Hecke
eigenspace $E_v(\pi, \alpha_v)$ at a finite place $v$ of a number field $F$ and proves the
invariance of unramified Satake parameters under continuous rank-cast equivalences of adelic
$\mathrm{GL}_n(\mathbb{A}_F)$-representations:

1. **Spherical Hecke eigenspace**: `sphericalEigenspace`, `mem_sphericalEigenspace_iff`, and
   `isClosed_sphericalEigenspace`.
2. **Rank-cast Satake parameter transport**: `hasUnramifiedSatakeParameter_of_castEquiv`.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.SphericalSatake.sphericalEigenspace`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.mem_sphericalEigenspace_iff`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.isClosed_sphericalEigenspace`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.hasUnramifiedSatakeParameter_of_castEquiv`
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex Filter IsDedekindDomain Matrix NumberField TauCeti
open scoped BigOperators InnerProductSpace MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.Automorphic.SphericalSatake

/-! ### 1. Closed Spherical Hecke Eigenspace -/

section SphericalEigenspace

variable {F : Type*} [Field F] [NumberField F]

private def hyperspecialFixedSubmodule (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) : Submodule ℂ H :=
  ⨅ k : localHyperspecialSubgroup F n v,
    LinearMap.ker ((π (glOfAdicCompletion F n v k.1)).toLinearMap - LinearMap.id)

private lemma mem_hyperspecialFixedSubmodule_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H} {x : H} :
    x ∈ hyperspecialFixedSubmodule n v π ↔
      ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x := by
  rw [hyperspecialFixedSubmodule, Submodule.mem_iInf]
  refine ⟨fun h k hk ↦ sub_eq_zero.mp (h ⟨k, hk⟩), fun h ⟨k, hk⟩ ↦ sub_eq_zero.mpr (h k hk)⟩

private lemma isClosed_hyperspecialFixedSubmodule (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    IsClosed (hyperspecialFixedSubmodule n v π : Set H) := by
  have hset : (hyperspecialFixedSubmodule n v π : Set H) =
      ⋂ k : localHyperspecialSubgroup F n v,
        {x : H | π (glOfAdicCompletion F n v k.1) x - x = 0} := by
    ext x
    simp [hyperspecialFixedSubmodule]
  rw [hset]
  exact isClosed_iInter fun k ↦
    isClosed_eq ((π (glOfAdicCompletion F n v k.1)).continuous.sub continuous_id) continuous_const

/-- Closed spherical Hecke eigenspace $E_v(\pi, \alpha_v) \le H$ of $K_v$-invariant vectors on
which every fundamental spherical Hecke operator acts by the Satake eigenvalue of $\alpha_v$. -/
@[expose]
def sphericalEigenspace (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (αv : Fin n → ℂˣ) : Submodule ℂ H where
  carrier :=
    { x : H |
      ∃ hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x,
        ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∀ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x }
  zero_mem' := by
    refine ⟨fun k _ ↦ map_zero _, fun ϖ _ k hfin ↦ ?_⟩
    rw [smul_zero]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    refine Quotient.inductionOn q fun u ↦ ?_
    rw [sphericalCosetTerm_mk, map_zero]
  add_mem' := by
    rintro x y ⟨hx_inv, hx_eig⟩ ⟨hy_inv, hy_eig⟩
    have hxy_inv : ∀ k ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k) (x + y) = x + y :=
      fun k hk ↦ by rw [map_add, hx_inv k hk, hy_inv k hk]
    refine ⟨hxy_inv, fun ϖ hϖ k hfin ↦ ?_⟩
    have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
        sphericalCosetTerm π (glOfAdicCompletion F n v) (x + y) hxy_inv ϖ (k.1 + 1) q =
          sphericalCosetTerm π (glOfAdicCompletion F n v) x hx_inv ϖ (k.1 + 1) q +
          sphericalCosetTerm π (glOfAdicCompletion F n v) y hy_inv ϖ (k.1 + 1) q := by
      intro q
      refine Quotient.inductionOn q fun u ↦ ?_
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, sphericalCosetTerm_mk, map_add]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib,
      hx_eig ϖ hϖ k hfin, hy_eig ϖ hϖ k hfin, smul_add]
  smul_mem' := by
    rintro c x ⟨hx_inv, hx_eig⟩
    have hcx_inv : ∀ k ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k) (c • x) = c • x :=
      fun k hk ↦ by rw [ContinuousLinearMap.map_smul, hx_inv k hk]
    refine ⟨hcx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
    have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
        sphericalCosetTerm π (glOfAdicCompletion F n v) (c • x) hcx_inv ϖ (k.1 + 1) q =
          c • sphericalCosetTerm π (glOfAdicCompletion F n v) x hx_inv ϖ (k.1 + 1) q := by
      intro q
      refine Quotient.inductionOn q fun u ↦ ?_
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, ContinuousLinearMap.map_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, hx_eig ϖ hϖ k hfin,
      smul_comm]

/-- Membership characterization for `sphericalEigenspace`. -/
theorem mem_sphericalEigenspace_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {αv : Fin n → ℂˣ} {x : H} :
    x ∈ sphericalEigenspace n v π αv ↔
      ∃ hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x,
        ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∀ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x := by
  rfl

/-- `sphericalEigenspace n v π αv` is a closed subspace of $H$. -/
theorem isClosed_sphericalEigenspace (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (αv : Fin n → ℂˣ) :
    IsClosed (sphericalEigenspace n v π αv : Set H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hmem hlim
  have hinv_seq : ∀ m, seq m ∈ hyperspecialFixedSubmodule n v π :=
    fun m ↦ mem_hyperspecialFixedSubmodule_iff.mpr (hmem m).choose
  have hx_fixed : x ∈ hyperspecialFixedSubmodule n v π :=
    (isClosed_hyperspecialFixedSubmodule n v π).mem_of_tendsto hlim
      (Eventually.of_forall hinv_seq)
  have hx_inv := mem_hyperspecialFixedSubmodule_iff.mp hx_fixed
  refine ⟨hx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
  let ftype := @Fintype.ofFinite _ hfin
  choose u_rep hu_rep using fun q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1) ↦ Quotient.exists_rep q
  let T_op : H →L[ℂ] H :=
    (@Finset.univ _ ftype).sum fun q ↦
      π (glOfAdicCompletion F n v ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1)))
  have hT_eq : ∀ (z : H) (hz : ∀ k₀ ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k₀) z = z),
      (@Finset.univ _ ftype).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) z hz ϖ (k.1 + 1)) = T_op z := by
    intro z hz
    rw [sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← hu_rep q, sphericalCosetTerm_mk]
  set eig : ℂ := ((Ideal.absNorm v.asIdeal : ℂ) ^
    ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
    MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
  have hseq_eq : ∀ m, T_op (seq m) = eig • (seq m) := by
    intro m
    rw [← hT_eq (seq m) (hmem m).choose]
    exact (hmem m).choose_spec ϖ hϖ k hfin
  have ht1 : Tendsto (fun m ↦ T_op (seq m)) atTop (𝓝 (T_op x)) :=
    (T_op.continuous.tendsto x).comp hlim
  have ht2 : Tendsto (fun m ↦ eig • seq m) atTop (𝓝 (eig • x)) :=
    hlim.const_smul eig
  rw [hT_eq x hx_inv]
  exact tendsto_nhds_unique ht1 (ht2.congr fun m ↦ (hseq_eq m).symm)

end SphericalEigenspace

/-! ### 2. Transport of Unramified Satake Parameters under Rank-Cast Equivalence -/

section SatakeTransport

private lemma ofMonoidHom_comp_refl {G H : Type*} [Monoid G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (π : ContRepresentation ℂ G H) :
    ContRepresentation.ofMonoidHom (π.toMonoidHom.comp (MulEquiv.refl G).toMonoidHom) = π := by
  cases π
  rfl

/-- **Transport of `HasUnramifiedSatakeParameter` along Rank-Cast Intertwining**: if `π₁` has
unramified Satake parameter `α` at `v` and is continuously intertwined with `π₂` along a rank-cast
equivalence `castEquiv hn`, then `π₂` has unramified Satake parameter `α ∘ Fin.cast hn.symm` at
`v`. -/
theorem hasUnramifiedSatakeParameter_of_castEquiv {F : Type*} [Field F] [NumberField F]
    (castEquiv : ∀ {a b : ℕ}, a = b →
      GL (Fin a) (AdeleRing (𝓞 F) F) ≃* GL (Fin b) (AdeleRing (𝓞 F) F))
    (hcast_rfl : ∀ m : ℕ,
      castEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) (AdeleRing (𝓞 F) F)))
    {n₁ n₂ : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ (GL (Fin n₁) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n₂) (AdeleRing (𝓞 F) F)) H₂}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n₁ → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π₁ v α)
    (hn : n₁ = n₂)
    (heqv : Nonempty (π₁.Equiv (ContRepresentation.ofMonoidHom
      (π₂.toMonoidHom.comp (castEquiv hn).toMonoidHom)))) :
    HasUnramifiedSatakeParameter π₂ v (fun k : Fin n₂ ↦ α (Fin.cast hn.symm k)) := by
  subst hn
  rcases heqv with ⟨φ⟩
  rw [hcast_rfl n₁, ofMonoidHom_comp_refl] at φ
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π₁ v α).mp hα
  have hinv₂ : ∀ k ∈ localHyperspecialSubgroup F n₁ v,
      π₂ (glOfAdicCompletion F n₁ v k) (φ x₀) = φ x₀ := by
    intro k hk
    have hint := φ.toContIntertwiningMap.isIntertwining (glOfAdicCompletion F n₁ v k) x₀
    change φ (π₁ (glOfAdicCompletion F n₁ v k) x₀) =
      π₂ (glOfAdicCompletion F n₁ v k) (φ x₀) at hint
    rw [← hint, hinv k hk]
  have hφx₀ : φ x₀ ≠ 0 := fun h0 ↦ hx₀ (EquivLike.injective φ (h0.trans (map_zero φ).symm))
  rw [hasUnramifiedSatakeParameter_iff]
  refine ⟨φ x₀, hinv₂, hφx₀, fun ϖ hϖ k ↦ ?_⟩
  obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
  refine ⟨hfin, ?_⟩
  have hterm : ∀ q : localHyperspecialSubgroup F n₁ v ⧸
      sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1),
      sphericalCosetTerm π₂ (glOfAdicCompletion F n₁ v) (φ x₀) hinv₂ ϖ (k.1 + 1) q =
        φ (sphericalCosetTerm π₁ (glOfAdicCompletion F n₁ v) x₀ hinv ϖ (k.1 + 1) q) := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk]
    have hint := φ.toContIntertwiningMap.isIntertwining
      (glOfAdicCompletion F n₁ v (u.1 * fundamentalCoweightDiag (n := n₁) ϖ (k.1 + 1))) x₀
    exact hint.symm
  have hmap_sum :
      (@Finset.univ (localHyperspecialSubgroup F n₁ v ⧸
          sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π₂ (glOfAdicCompletion F n₁ v) (φ x₀) hinv₂ ϖ (k.1 + 1)) =
      φ ((@Finset.univ (localHyperspecialSubgroup F n₁ v ⧸
          sphericalDoubleCosetStab F n₁ v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π₁ (glOfAdicCompletion F n₁ v) x₀ hinv ϖ (k.1 + 1))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hterm q
  rw [hmap_sum, hsum, map_smul]
  rfl

end SatakeTransport

end PaperLib.NumberTheory.Automorphic.SphericalSatake
