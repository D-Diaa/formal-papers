module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.Module.Torsion.Snake

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Coprime Galois Averaging, Cyclotomic Descent, and Root-of-Unity $K_2$-Torsion Symbols

Under standard Lean axioms, this module develops classical coprime Galois averaging and
root-of-unity $K_2^{\mathrm{M}}$-torsion symbol infrastructure across prime-cyclotomic extensions,
following J. Tate (*Invent. Math.* **36**, 1976, §3 Theorem 3.1 and §5 Theorem 5.1) and C. Soulé
(*Invent. Math.* **55**, 1979, §III):

1. **Coprime Galois averaging and $\Delta = \mathrm{Gal}(F(\zeta_p)/F)$ descent**: Reynolds
   averaging projection `reynoldsProj`, complementary direct-sum decomposition
   $M \simeqₗ[R] M^\Delta \times I_\Delta M$, canonical isomorphism
   $M^\Delta \simeqₗ[R] M_\Delta$ (`invariantsEquivCoinvariants`), exactness of $M \mapsto M^\Delta$
   (`invariantsMap_surjective`, `invariantsMap_exact`), transfer–restriction splitting
   (`transferRestrictionEquiv`, `ambientTransferRestrictionEquiv`), and coprime cyclotomic degree
   invertibility in $\mathbb{Z}/p^n\mathbb{Z}$ and $\mathbb{Z}_p$ for $F(\zeta_p)/F$.
2. **Root-of-unity $K_2^{\mathrm{M}}$-torsion symbols and cyclic Hilbert-90 torsion criteria**:
   homomorphism $\theta_\zeta : \mathrm{Additive}(E^\times) \toₗ[\mathbb{Z}] K_2^{\mathrm{M}}(E)[m]$
   (`rootTorsionSymbol`) and Kummer quotient factorization (`rootTorsionSymbolMod`), root-power
   linearity, Steinberg and odd-order diagonal vanishing, cyclotomic-character Galois equivariance
   (`gal_rootTorsionSymbol_autToPow`), obstruction exactness (`exact_torsionQuot_mulMod`), Kummer
   coboundaries (`kummer_coboundary_eq_rootTorsionSymbol`), and coprime $\Delta$-descent
   (`invariantsTorsionObstructionEquiv`).
3. **Concrete witnesses and characteristic-$p$ sharpness counterexamples**: exact degree
   $|\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})| = p - 1$ for primes $p$, nontriviality of
   $\theta_{-1}(\log(-1)) = \{-1, -1\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})[2]$, and failure of
   transfer–restriction, $M^\Delta \to M_\Delta$ bijectivity, and right-exactness of $(-)^{\Delta}$
   when $|\Delta| = p$ acts in characteristic $p$ (in particular at $p = 2$).

## Main declarations

* `Iwasawa.SteinbergNormDescent.reynoldsProj`,
  `Iwasawa.SteinbergNormDescent.reynoldsToInvariants`,
  `Iwasawa.SteinbergNormDescent.invariantsToCoinvariants`,
  `Iwasawa.SteinbergNormDescent.invariantsMap`,
  `Iwasawa.SteinbergNormDescent.moduleEquivInvariantsProdKer`,
  `Iwasawa.SteinbergNormDescent.invariantsEquivCoinvariants`,
  `Iwasawa.SteinbergNormDescent.invariantsMap_exact`,
  `Iwasawa.SteinbergNormDescent.transferRestrictionEquiv`,
  `Iwasawa.SteinbergNormDescent.ambientTransferRestrictionEquiv`.
* `Iwasawa.SteinbergNormDescent.isCyclotomicExtension_adjoin_prime`,
  `Iwasawa.SteinbergNormDescent.card_gal_adjoin_dvd_sub_one`,
  `Iwasawa.SteinbergNormDescent.coprime_card_gal_adjoin`,
  `Iwasawa.SteinbergNormDescent.isUnit_card_gal_adjoin_zmod_pow`,
  `Iwasawa.SteinbergNormDescent.isUnit_card_gal_adjoin_padicInt`.
* `Iwasawa.SteinbergNormDescent.milnorKTwoTorsion`,
  `Iwasawa.SteinbergNormDescent.rootTorsionSymbol`,
  `Iwasawa.SteinbergNormDescent.rootTorsionSymbolMod`,
  `Iwasawa.SteinbergNormDescent.gal_rootTorsionSymbol_autToPow`,
  `Iwasawa.SteinbergNormDescent.exact_torsionQuot_mulMod`,
  `Iwasawa.SteinbergNormDescent.kummer_coboundary_eq_rootTorsionSymbol`,
  `Iwasawa.SteinbergNormDescent.invariantsTorsionObstructionEquiv`.
* `Iwasawa.SteinbergNormDescent.card_gal_cyclotomicField_rat_eq`,
  `Iwasawa.SteinbergNormDescent.rootTorsionSymbol_rat_neg_one_ne_zero`,
  `Iwasawa.SteinbergNormDescent.shearRep`,
  `Iwasawa.SteinbergNormDescent.not_bijective_shearRep_invariantsToCoinvariants`,
  `Iwasawa.SteinbergNormDescent.not_surjective_shearRep_invariantsMap_snd`.
-/

public section

open Function Polynomial Representation Submodule
open scoped Pointwise Cyclotomic

namespace PaperLib.NumberTheory.Iwasawa.SteinbergNormDescent

/-! ### 1. Coprime Galois Averaging, Exact Invariants, and Cyclotomic Degree -/

section InvariantsComparison

variable {R Δ M : Type*} [CommRing R] [Group Δ] [AddCommGroup M] [Module R M]

/-- Canonical $R$-linear comparison homomorphism $\Phi_\Delta : M^\Delta \to M_\Delta$. -/
@[expose]
noncomputable def invariantsToCoinvariants (ρ : Representation R Δ M) :
    ρ.invariants →ₗ[R] Coinvariants ρ :=
  Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype

/-- Pointwise evaluation of `invariantsToCoinvariants` on $x \in M^\Delta$. -/
@[simp]
theorem invariantsToCoinvariants_apply (ρ : Representation R Δ M) (x : ρ.invariants) :
    invariantsToCoinvariants ρ x = Coinvariants.mk ρ x.1 := rfl

end InvariantsComparison

section ReynoldsSingle

variable {R Δ M : Type*} [CommRing R] [Group Δ] [Fintype Δ] [AddCommGroup M] [Module R M]

/-- On $m \in M^\Delta$, the group norm $N_\Delta = \sum_{\delta \in \Delta} \rho(\delta)$ acts as
scalar multiplication by $|\Delta|$. -/
theorem norm_apply_of_mem_invariants (ρ : Representation R Δ M) {m : M} (hm : m ∈ ρ.invariants) :
    ρ.norm m = (Fintype.card Δ : R) • m := by
  change (∑ δ : Δ, ρ δ) m = (Fintype.card Δ : R) • m
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun δ _ ↦ hm δ, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- **Reynolds averaging operator** $e_\Delta = (|\Delta| \cdot 1_R)^{-1} \sum_{\delta \in \Delta}
\rho(\delta) : M \toₗ[R] M$ when $|\Delta| \in R^\times$. -/
@[expose]
noncomputable def reynoldsProj (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R)) :
    M →ₗ[R] M :=
  (↑hcard.unit⁻¹ : R) • ρ.norm

/-- Pointwise evaluation of `reynoldsProj` in terms of `Representation.norm`. -/
@[simp]
theorem reynoldsProj_apply (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R))
    (m : M) : reynoldsProj ρ hcard m = (↑hcard.unit⁻¹ : R) • ρ.norm m := rfl

/-- Every image vector `reynoldsProj ρ hcard m` lies in $M^\Delta$. -/
theorem reynoldsProj_mem_invariants (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (m : M) : reynoldsProj ρ hcard m ∈ ρ.invariants :=
  fun δ ↦ by rw [reynoldsProj_apply, map_smul, ρ.self_norm_apply]

/-- `reynoldsProj` is invariant under precomposition by each $\delta \in \Delta$. -/
theorem reynoldsProj_rho_apply (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R))
    (δ : Δ) (m : M) : reynoldsProj ρ hcard (ρ δ m) = reynoldsProj ρ hcard m := by
  rw [reynoldsProj_apply, reynoldsProj_apply, ρ.norm_self_apply]

/-- `reynoldsProj` fixes every element of $M^\Delta$. -/
theorem reynoldsProj_eq_self_of_mem_invariants (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) {m : M} (hm : m ∈ ρ.invariants) :
    reynoldsProj ρ hcard m = m := by
  rw [reynoldsProj_apply, norm_apply_of_mem_invariants ρ hm, smul_smul, hcard.val_inv_mul,
    one_smul]

/-- Corestricted Reynolds projection $p_\Delta : M \toₗ[R] M^\Delta$ onto $\Delta$-invariants. -/
@[expose]
noncomputable def reynoldsToInvariants (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) : M →ₗ[R] ρ.invariants :=
  (reynoldsProj ρ hcard).codRestrict ρ.invariants (reynoldsProj_mem_invariants ρ hcard)

/-- Coercion of `reynoldsToInvariants ρ hcard m` to $M$ equals `reynoldsProj ρ hcard m`. -/
@[simp]
theorem coe_reynoldsToInvariants_apply (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (m : M) :
    (reynoldsToInvariants ρ hcard m : M) = reynoldsProj ρ hcard m := rfl

/-- `reynoldsToInvariants` is a left inverse to the inclusion $M^\Delta \hookrightarrow M$. -/
@[simp]
theorem reynoldsToInvariants_coe (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R))
    (x : ρ.invariants) : reynoldsToInvariants ρ hcard x.1 = x :=
  Subtype.ext (reynoldsProj_eq_self_of_mem_invariants ρ hcard x.2)

/-- Idempotence $e_\Delta \circ e_\Delta = e_\Delta$ of the Reynolds averaging operator. -/
@[simp]
theorem reynoldsProj_comp_self (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R)) :
    reynoldsProj ρ hcard ∘ₗ reynoldsProj ρ hcard = reynoldsProj ρ hcard :=
  LinearMap.ext fun m ↦
    reynoldsProj_eq_self_of_mem_invariants ρ hcard (reynoldsProj_mem_invariants ρ hcard m)

/-- `reynoldsProj` is an idempotent element in `Module.End R M`. -/
theorem isIdempotentElem_reynoldsProj (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) : IsIdempotentElem (reynoldsProj ρ hcard) :=
  reynoldsProj_comp_self ρ hcard

/-- The range of $e_\Delta$ equals the invariants submodule $M^\Delta$. -/
@[simp]
theorem range_reynoldsProj (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R)) :
    LinearMap.range (reynoldsProj ρ hcard) = ρ.invariants := by
  refine le_antisymm ?_ fun m hm ↦ ⟨m, reynoldsProj_eq_self_of_mem_invariants ρ hcard hm⟩
  rintro _ ⟨m, rfl⟩; exact reynoldsProj_mem_invariants ρ hcard m

/-- Every difference $m - e_\Delta(m)$ lies in the augmentation submodule $I_\Delta M$. -/
theorem sub_reynoldsProj_mem_coinvariantsKer (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (m : M) :
    m - reynoldsProj ρ hcard m ∈ Coinvariants.ker ρ := by
  have hsum : (Fintype.card Δ : R) • m - ρ.norm m = -∑ δ : Δ, (ρ δ m - m) := by
    change (Fintype.card Δ : R) • m - (∑ δ : Δ, ρ δ) m = -∑ δ : Δ, (ρ δ m - m)
    rw [LinearMap.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul, neg_sub]
  have hmem : (Fintype.card Δ : R) • m - ρ.norm m ∈ Coinvariants.ker ρ := by
    rw [hsum]; exact neg_mem (sum_mem fun δ _ ↦ Coinvariants.sub_mem_ker δ m)
  have hscale : (↑hcard.unit⁻¹ : R) • ((Fintype.card Δ : R) • m - ρ.norm m) =
      m - reynoldsProj ρ hcard m := by
    rw [smul_sub, smul_smul, hcard.val_inv_mul, one_smul, reynoldsProj_apply]
  rw [← hscale]; exact smul_mem (Coinvariants.ker ρ) (↑hcard.unit⁻¹ : R) hmem

/-- The kernel of $e_\Delta$ equals the augmentation submodule $I_\Delta M$. -/
@[simp]
theorem ker_reynoldsProj (ρ : Representation R Δ M) (hcard : IsUnit (Fintype.card Δ : R)) :
    LinearMap.ker (reynoldsProj ρ hcard) = Coinvariants.ker ρ := by
  refine le_antisymm (fun m hm ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsub := sub_reynoldsProj_mem_coinvariantsKer ρ hcard m
    rwa [LinearMap.mem_ker.mp hm, sub_zero] at hsub
  · rintro _ ⟨⟨δ, m⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, reynoldsProj_rho_apply, sub_self]

/-- When $|\Delta| \in R^\times$, $M^\Delta$ and $I_\Delta M$ are complementary submodules. -/
theorem isCompl_invariants_coinvariantsKer (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) : IsCompl ρ.invariants (Coinvariants.ker ρ) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; intro m hm; rw [Submodule.mem_bot]
    have hfix := reynoldsProj_eq_self_of_mem_invariants ρ hcard hm.1
    have hmem_ker : m ∈ LinearMap.ker (reynoldsProj ρ hcard) :=
      (ker_reynoldsProj ρ hcard).symm ▸ hm.2
    exact hfix.symm.trans (LinearMap.mem_ker.mp hmem_ker)
  · rw [eq_top_iff]; intro m _
    have hdec : m = reynoldsProj ρ hcard m + (m - reynoldsProj ρ hcard m) :=
      (add_sub_cancel _ _).symm
    rw [hdec]
    exact Submodule.add_mem_sup (reynoldsProj_mem_invariants ρ hcard m)
      (sub_reynoldsProj_mem_coinvariantsKer ρ hcard m)

/-- Direct-sum decomposition $M \simeqₗ[R] M^\Delta \times I_\Delta M$ when $|\Delta| \in R^\times$.
-/
@[expose]
noncomputable def moduleEquivInvariantsProdKer (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) : M ≃ₗ[R] ρ.invariants × Coinvariants.ker ρ where
  toFun m := (reynoldsToInvariants ρ hcard m,
    ⟨m - reynoldsProj ρ hcard m, sub_reynoldsProj_mem_coinvariantsKer ρ hcard m⟩)
  invFun p := p.1.1 + p.2.1
  left_inv m := add_sub_cancel (reynoldsProj ρ hcard m) m
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hy_ker : y ∈ LinearMap.ker (reynoldsProj ρ hcard) :=
      (ker_reynoldsProj ρ hcard).symm ▸ hy
    have hy0 : reynoldsProj ρ hcard y = 0 := LinearMap.mem_ker.mp hy_ker
    have hxy : reynoldsProj ρ hcard (x + y) = x := by
      rw [map_add, reynoldsProj_eq_self_of_mem_invariants ρ hcard hx, hy0, add_zero]
    refine Prod.ext (Subtype.ext hxy) (Subtype.ext ?_)
    change (x + y) - reynoldsProj ρ hcard (x + y) = y
    rw [hxy, add_sub_cancel_left]
  map_add' m₁ m₂ := Prod.ext (map_add _ m₁ m₂) <| Subtype.ext <| by
    change (m₁ + m₂) - reynoldsProj ρ hcard (m₁ + m₂) =
      (m₁ - reynoldsProj ρ hcard m₁) + (m₂ - reynoldsProj ρ hcard m₂)
    rw [map_add]; abel
  map_smul' r m := Prod.ext (map_smul _ r m) <| Subtype.ext <| by
    change r • m - reynoldsProj ρ hcard (r • m) = r • (m - reynoldsProj ρ hcard m)
    rw [map_smul, smul_sub]

/-- **Canonical $R$-linear isomorphism $M^\Delta \simeqₗ[R] M_\Delta$** when $|\Delta| \in
R^\times$. -/
@[expose]
noncomputable def invariantsEquivCoinvariants (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) : ρ.invariants ≃ₗ[R] Coinvariants ρ where
  toFun := invariantsToCoinvariants ρ
  invFun := Coinvariants.lift ρ (reynoldsToInvariants ρ hcard) fun δ ↦
    LinearMap.ext fun m ↦ Subtype.ext (reynoldsProj_rho_apply ρ hcard δ m)
  left_inv x := by
    simp only [invariantsToCoinvariants_apply, Coinvariants.lift_mk, reynoldsToInvariants_coe]
  right_inv q := Coinvariants.induction_on q fun m ↦ by
    simp only [Coinvariants.lift_mk, invariantsToCoinvariants_apply,
      coe_reynoldsToInvariants_apply, eq_comm, Coinvariants.mk_eq_iff]
    exact sub_reynoldsProj_mem_coinvariantsKer ρ hcard m
  map_add' := (invariantsToCoinvariants ρ).map_add
  map_smul' := (invariantsToCoinvariants ρ).map_smul

/-- Forward evaluation of `invariantsEquivCoinvariants` agrees with `invariantsToCoinvariants`. -/
@[simp]
theorem invariantsEquivCoinvariants_apply (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (x : ρ.invariants) :
    invariantsEquivCoinvariants ρ hcard x = Coinvariants.mk ρ x.1 := rfl

/-- Inverse evaluation of `invariantsEquivCoinvariants` on `[m]` gives `reynoldsToInvariants`. -/
@[simp]
theorem invariantsEquivCoinvariants_symm_mk (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (m : M) :
    (invariantsEquivCoinvariants ρ hcard).symm (Coinvariants.mk ρ m) =
      reynoldsToInvariants ρ hcard m := rfl

end ReynoldsSingle

section ExactInvariants

variable {R Δ M₁ M₂ M₃ : Type*} [CommRing R] [Group Δ] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {ρ₁ : Representation R Δ M₁} {ρ₂ : Representation R Δ M₂} {ρ₃ : Representation R Δ M₃}

private theorem intertwiningMap_apply (f : IntertwiningMap ρ₁ ρ₂) (δ : Δ) (m : M₁) :
    f.toLinearMap (ρ₁ δ m) = ρ₂ δ (f.toLinearMap m) :=
  LinearMap.congr_fun (f.isIntertwining' δ) m

/-- Functorial action $f^\Delta : M_1^\Delta \toₗ[R] M_2^\Delta$ of an intertwining map $f$. -/
@[expose]
noncomputable def invariantsMap (f : IntertwiningMap ρ₁ ρ₂) : ρ₁.invariants →ₗ[R] ρ₂.invariants :=
  f.toLinearMap.restrict fun x hx δ ↦ by rw [← intertwiningMap_apply f δ x, hx δ]

/-- Coercion of `invariantsMap f x` to $M_2$ equals `f x.1`. -/
@[simp]
theorem coe_invariantsMap_apply (f : IntertwiningMap ρ₁ ρ₂) (x : ρ₁.invariants) :
    (invariantsMap f x : M₂) = f.toLinearMap x.1 := rfl

/-- Unconditional preservation of injections by `invariantsMap`. -/
theorem invariantsMap_injective (f : IntertwiningMap ρ₁ ρ₂) (hf : Injective f.toLinearMap) :
    Injective (invariantsMap f) :=
  fun _ _ hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Any $\Delta$-intertwining map commutes with `Representation.norm`. -/
theorem intertwiningMap_norm_apply [Fintype Δ] (f : IntertwiningMap ρ₁ ρ₂) (m : M₁) :
    f.toLinearMap (ρ₁.norm m) = ρ₂.norm (f.toLinearMap m) := by
  change f.toLinearMap ((∑ δ : Δ, ρ₁ δ) m) = (∑ δ : Δ, ρ₂ δ) (f.toLinearMap m)
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun δ _ ↦ intertwiningMap_apply f δ m

/-- Any $\Delta$-intertwining map commutes with `reynoldsProj`. -/
theorem intertwiningMap_reynoldsProj [Fintype Δ] (f : IntertwiningMap ρ₁ ρ₂)
    (hcard : IsUnit (Fintype.card Δ : R)) (m : M₁) :
    f.toLinearMap (reynoldsProj ρ₁ hcard m) = reynoldsProj ρ₂ hcard (f.toLinearMap m) := by
  rw [reynoldsProj_apply, reynoldsProj_apply, map_smul, intertwiningMap_norm_apply]

/-- **Surjectivity of invariants under coprime group order**: if $g$ is surjective and
$|\Delta| \in R^\times$, then $g^\Delta : M_1^\Delta \to M_2^\Delta$ is surjective. -/
theorem invariantsMap_surjective [Fintype Δ] (g : IntertwiningMap ρ₁ ρ₂)
    (hcard : IsUnit (Fintype.card Δ : R)) (hg : Surjective g.toLinearMap) :
    Surjective (invariantsMap g) := fun z ↦ by
  obtain ⟨y, hy⟩ := hg z.1
  refine ⟨reynoldsToInvariants ρ₁ hcard y, Subtype.ext ?_⟩
  rw [coe_invariantsMap_apply, coe_reynoldsToInvariants_apply, intertwiningMap_reynoldsProj, hy,
    reynoldsProj_eq_self_of_mem_invariants ρ₂ hcard z.2]

/-- **Exactness of the invariants functor $M \mapsto M^\Delta$** when $|\Delta| \in R^\times$. -/
theorem invariantsMap_exact [Fintype Δ] (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hcard : IsUnit (Fintype.card Δ : R)) (hfg : Exact f.toLinearMap g.toLinearMap) :
    Exact (invariantsMap f) (invariantsMap g) := fun y ↦ by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hfg y.1).mp (congrArg Subtype.val hy)
    refine ⟨reynoldsToInvariants ρ₁ hcard x, Subtype.ext ?_⟩
    rw [coe_invariantsMap_apply, coe_reynoldsToInvariants_apply, intertwiningMap_reynoldsProj, hx,
      reynoldsProj_eq_self_of_mem_invariants ρ₂ hcard y.2]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero x.1)

end ExactInvariants

section TransferRestriction

variable {R Δ A M : Type*} [CommRing R] [Group Δ] [Fintype Δ] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M]

/-- **Transfer–restriction isomorphism**: if $|\Delta| \in R^\times$, $c \circ r = |\Delta| \cdot
\mathrm{id}_A$, and $r \circ c = |\Delta| \cdot \mathrm{id}_{M^\Delta}$, then $r$ upgrades to an
$R$-linear isomorphism $A \simeqₗ[R] M^\Delta$ with inverse $|\Delta|^{-1} c$. -/
@[expose]
noncomputable def transferRestrictionEquiv (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (r : A →ₗ[R] ρ.invariants) (c : ρ.invariants →ₗ[R] A)
    (hcr : ∀ a : A, c (r a) = (Fintype.card Δ : R) • a)
    (hrc : ∀ x : ρ.invariants, r (c x) = (Fintype.card Δ : R) • x) :
    A ≃ₗ[R] ρ.invariants where
  toFun := r
  invFun x := (↑hcard.unit⁻¹ : R) • c x
  left_inv a := by dsimp only; rw [hcr a, smul_smul, hcard.val_inv_mul, one_smul]
  right_inv x := by dsimp only; rw [map_smul, hrc x, smul_smul, hcard.val_inv_mul, one_smul]
  map_add' := r.map_add
  map_smul' := r.map_smul

/-- Forward evaluation of `transferRestrictionEquiv` agrees with $r$. -/
@[simp]
theorem transferRestrictionEquiv_apply (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (r : A →ₗ[R] ρ.invariants) (c : ρ.invariants →ₗ[R] A)
    (hcr : ∀ a : A, c (r a) = (Fintype.card Δ : R) • a)
    (hrc : ∀ x : ρ.invariants, r (c x) = (Fintype.card Δ : R) • x) (a : A) :
    transferRestrictionEquiv ρ hcard r c hcr hrc a = r a := rfl

/-- Inverse evaluation of `transferRestrictionEquiv` equals $|\Delta|^{-1} c(x)$. -/
@[simp]
theorem transferRestrictionEquiv_symm_apply (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (r : A →ₗ[R] ρ.invariants) (c : ρ.invariants →ₗ[R] A)
    (hcr : ∀ a : A, c (r a) = (Fintype.card Δ : R) • a)
    (hrc : ∀ x : ρ.invariants, r (c x) = (Fintype.card Δ : R) • x) (x : ρ.invariants) :
    (transferRestrictionEquiv ρ hcard r c hcr hrc).symm x = (↑hcard.unit⁻¹ : R) • c x := rfl

/-- **Ambient transfer–restriction isomorphism** for $\mathrm{res} : A \toₗ[R] M$ landing in
$M^\Delta$ and $\mathrm{cor} : M \toₗ[R] A$ with $\mathrm{cor} \circ \mathrm{res} = |\Delta| \cdot
\mathrm{id}_A$ and $\mathrm{res} \circ \mathrm{cor} = N_\Delta$. -/
@[expose]
noncomputable def ambientTransferRestrictionEquiv (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (res : A →ₗ[R] M) (cor : M →ₗ[R] A)
    (hres_inv : ∀ (δ : Δ) (a : A), ρ δ (res a) = res a)
    (hcr : ∀ a : A, cor (res a) = (Fintype.card Δ : R) • a)
    (hrc : ∀ m : M, res (cor m) = ρ.norm m) :
    A ≃ₗ[R] ρ.invariants :=
  transferRestrictionEquiv ρ hcard
    (res.codRestrict ρ.invariants fun a δ ↦ hres_inv δ a)
    (cor ∘ₗ ρ.invariants.subtype) hcr
    (fun x ↦ Subtype.ext ((hrc x.1).trans (norm_apply_of_mem_invariants ρ x.2)))

/-- Coercion of `ambientTransferRestrictionEquiv` to $M$ recovers `res a`. -/
@[simp]
theorem coe_ambientTransferRestrictionEquiv_apply (ρ : Representation R Δ M)
    (hcard : IsUnit (Fintype.card Δ : R)) (res : A →ₗ[R] M) (cor : M →ₗ[R] A)
    (hres_inv : ∀ (δ : Δ) (a : A), ρ δ (res a) = res a)
    (hcr : ∀ a : A, cor (res a) = (Fintype.card Δ : R) • a)
    (hrc : ∀ m : M, res (cor m) = ρ.norm m) (a : A) :
    (ambientTransferRestrictionEquiv ρ hcard res cor hres_inv hcr hrc a : M) = res a := rfl

end TransferRestriction

section CyclotomicCoprimeDescent

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Adjoining a primitive $p$-th root of unity $\zeta \in E$ to $F$ yields an
`IsCyclotomicExtension {p} F` intermediate field. -/
theorem isCyclotomicExtension_adjoin_prime {p : ℕ} (hp : p.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ p) :
    IsCyclotomicExtension {p} F (IntermediateField.adjoin F ({ζ} : Set E)) := by
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  have halg : IsAlgebraic F ζ :=
    ⟨X ^ p - 1, (monic_X_pow_sub_C (1 : F) hp.ne_zero).ne_zero, by simp [hζ.pow_eq_one]⟩
  change IsCyclotomicExtension {p} F (IntermediateField.adjoin F ({ζ} : Set E)).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  exact hζ.adjoin_isCyclotomicExtension F

/-- For prime $p$ and primitive $p$-th root of unity $\zeta \in E$, $|\mathrm{Gal}(F(\zeta)/F)|$
divides $p - 1$. -/
theorem card_gal_adjoin_dvd_sub_one {p : ℕ} (hp : p.Prime) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Nat.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E)) ∣ p - 1 := by
  let L := IntermediateField.adjoin F ({ζ} : Set E)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set E) rfl⟩
  have hζL : IsPrimitiveRoot ζL p :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  have hCyc : IsCyclotomicExtension {p} F L := isCyclotomicExtension_adjoin_prime hp hζ
  have hdvd : Nat.card (L ≃ₐ[F] L) ∣ Nat.card (ZMod p)ˣ :=
    Subgroup.card_dvd_of_injective (hζL.autToPow F) (hζL.autToPow_injective F)
  have hcardZ : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rwa [hcardZ] at hdvd

/-- The order of $\Delta = \mathrm{Gal}(F(\zeta)/F)$ is coprime to $p$. -/
theorem coprime_card_gal_adjoin {p : ℕ} (hp : p.Prime) {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Nat.Coprime
      (Nat.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
        IntermediateField.adjoin F ({ζ} : Set E))) p := by
  refine Nat.coprime_comm.mp <| (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdiv ↦ ?_
  have hp1 : 1 < p := hp.one_lt
  have hle : p ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) (hdiv.trans (card_gal_adjoin_dvd_sub_one hp hζ))
  omega

/-- $(|\mathrm{Gal}(F(\zeta)/F)| : \mathbb{Z}/p^n\mathbb{Z})$ is a unit in `ZMod (p ^ n)` for all
$n \in \mathbb{N}$. -/
theorem isUnit_card_gal_adjoin_zmod_pow {p : ℕ} (hp : p.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ p) (n : ℕ) :
    IsUnit ((Nat.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E)) : ℕ) : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime _ (p ^ n)).mpr ((coprime_card_gal_adjoin hp hζ).pow_right n)

/-- $(|\mathrm{Gal}(F(\zeta)/F)| : \mathbb{Z}_p)$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_card_gal_adjoin_padicInt {p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ p) :
    IsUnit ((Nat.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E)) : ℕ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (coprime_card_gal_adjoin (Fact.out : p.Prime) hζ).symm

end CyclotomicCoprimeDescent

/-! ### 2. Root-of-Unity $K_2$-Torsion Symbols and Cyclic Hilbert-90 Criteria -/

section RootOfUnityTorsionCommRing

/-- The $m$-torsion $\mathbb{Z}$-submodule $K_2^{\mathrm{M}}(E)[m]$ of $K_2^{\mathrm{M}}(E)$. -/
noncomputable abbrev milnorKTwoTorsion (E : Type*) [CommRing E] (m : ℕ) :
    Submodule ℤ (MilnorKTheory.MilnorKGroup E 2) :=
  Submodule.torsionBy ℤ (MilnorKTheory.MilnorKGroup E 2) (m : ℤ)

/-- Membership in `milnorKTwoTorsion E m` is equivalent to $m \cdot x = 0$. -/
theorem mem_milnorKTwoTorsion_iff {E : Type*} [CommRing E] {m : ℕ}
    {x : MilnorKTheory.MilnorKGroup E 2} :
    x ∈ milnorKTwoTorsion E m ↔ m • x = 0 := by
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]

/-- Functorial pushforward $\varphi_* : K_2^{\mathrm{M}}(E)[m] \toₗ[\mathbb{Z}]
K_2^{\mathrm{M}}(E')[m]$ attached to $\varphi : E \to+* E'$. -/
@[expose]
noncomputable def milnorKTwoTorsionMap {E E' : Type*} [CommRing E] [CommRing E']
    (φ : E →+* E') (m : ℕ) : milnorKTwoTorsion E m →ₗ[ℤ] milnorKTwoTorsion E' m :=
  TauCeti.torsionByMap (m : ℤ) (MilnorKTheory.MilnorKGroup.map 2 φ).toIntLinearMap

/-- Coercion of `milnorKTwoTorsionMap φ m x` equals `MilnorKGroup.map 2 φ x.1`. -/
@[simp]
theorem coe_milnorKTwoTorsionMap_apply {E E' : Type*} [CommRing E] [CommRing E']
    (φ : E →+* E') (m : ℕ) (x : milnorKTwoTorsion E m) :
    (milnorKTwoTorsionMap φ m x : MilnorKTheory.MilnorKGroup E' 2) =
      MilnorKTheory.MilnorKGroup.map 2 φ x.1 := by
  rw [milnorKTwoTorsionMap, TauCeti.coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap]

/-- Identity functoriality of `milnorKTwoTorsionMap`. -/
@[simp]
theorem milnorKTwoTorsionMap_id (E : Type*) [CommRing E] (m : ℕ) :
    milnorKTwoTorsionMap (RingHom.id E) m = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_milnorKTwoTorsionMap_apply, MilnorKTheory.MilnorKGroup.map_id, AddMonoidHom.id_apply,
    LinearMap.id_apply]

/-- Composition functoriality of `milnorKTwoTorsionMap`. -/
@[simp]
theorem milnorKTwoTorsionMap_comp {E E' E'' : Type*} [CommRing E] [CommRing E'] [CommRing E'']
    (ψ : E' →+* E'') (φ : E →+* E') (m : ℕ) :
    milnorKTwoTorsionMap (ψ.comp φ) m =
      milnorKTwoTorsionMap ψ m ∘ₗ milnorKTwoTorsionMap φ m := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_milnorKTwoTorsionMap_apply, LinearMap.comp_apply, coe_milnorKTwoTorsionMap_apply,
    coe_milnorKTwoTorsionMap_apply, MilnorKTheory.MilnorKGroup.map_comp, AddMonoidHom.comp_apply]

/-- For $\zeta \in E^\times$ with $\zeta^m = 1$, $m \cdot \{\zeta, a\} = 0$ in
$K_2^{\mathrm{M}}(E)$. -/
theorem nsmul_symbol₂_eq_zero_of_pow_eq_one {E : Type*} [CommRing E] {m : ℕ} {ζ : Eˣ}
    (hζ : ζ ^ m = 1) (a : Eˣ) : m • MilnorKTheory.symbol₂ ζ a = 0 := by
  rw [← MilnorKTheory.symbol₂_pow_left, hζ, MilnorKTheory.symbol₂_one_left]

/-- **Root-of-unity torsion symbol** $\theta_\zeta : \mathrm{Additive}(E^\times) \toₗ[\mathbb{Z}]
K_2^{\mathrm{M}}(E)[m]$ sending $\log a \mapsto \{\zeta, a\}$ for $\zeta^m = 1$. -/
@[expose]
noncomputable def rootTorsionSymbol {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1) :
    Additive Eˣ →ₗ[ℤ] milnorKTwoTorsion E m :=
  AddMonoidHom.toIntLinearMap
    { toFun x := ⟨MilnorKTheory.symbol₂ ζ (Additive.toMul x),
        mem_milnorKTwoTorsion_iff.mpr (nsmul_symbol₂_eq_zero_of_pow_eq_one hζ (Additive.toMul x))⟩
      map_zero' := Subtype.ext (by simp)
      map_add' x y := Subtype.ext (MilnorKTheory.symbol₂_mul_right ζ
        (Additive.toMul x) (Additive.toMul y)) }

/-- Coercion of `rootTorsionSymbol ζ hζ x` for arbitrary $x \in \mathrm{Additive}(E^\times)$. -/
@[simp]
theorem coe_rootTorsionSymbol_apply {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (x : Additive Eˣ) :
    (rootTorsionSymbol ζ hζ x : MilnorKTheory.MilnorKGroup E 2) =
      MilnorKTheory.symbol₂ ζ (Additive.toMul x) := by
  rw [rootTorsionSymbol, AddMonoidHom.coe_toIntLinearMap]; rfl

/-- Coercion of `rootTorsionSymbol ζ hζ (Additive.ofMul a)` equals `MilnorKTheory.symbol₂ ζ a`. -/
theorem coe_rootTorsionSymbol_ofMul {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (a : Eˣ) :
    (rootTorsionSymbol ζ hζ (Additive.ofMul a) : MilnorKTheory.MilnorKGroup E 2) =
      MilnorKTheory.symbol₂ ζ a :=
  coe_rootTorsionSymbol_apply ζ hζ (Additive.ofMul a)

/-- Factorization $\overline{\theta}_\zeta : \mathrm{Additive}(E^\times) / m \toₗ[\mathbb{Z}]
K_2^{\mathrm{M}}(E)[m]$ through the mod-$m$ Kummer unit quotient. -/
@[expose]
noncomputable def rootTorsionSymbolMod {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) :
    QuotSMulTop (m : ℤ) (Additive Eˣ) →ₗ[ℤ] milnorKTwoTorsion E m :=
  Submodule.liftQ ((m : ℤ) • (⊤ : Submodule ℤ (Additive Eˣ))) (rootTorsionSymbol ζ hζ) <| by
    rintro _ ⟨x, -, hx⟩
    simp only [DistribSMul.toLinearMap_apply] at hx
    subst hx
    rw [LinearMap.mem_ker, map_zsmul, natCast_zsmul]
    exact Subtype.ext (mem_milnorKTwoTorsion_iff.mp (rootTorsionSymbol ζ hζ x).2)

/-- Evaluation of `rootTorsionSymbolMod` on the mod-$m$ class of $x$. -/
@[simp]
theorem rootTorsionSymbolMod_mk {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (x : Additive Eˣ) :
    rootTorsionSymbolMod ζ hζ (Submodule.Quotient.mk x) = rootTorsionSymbol ζ hζ x := rfl

/-- Natural-power compatibility $\theta_{\zeta^d} = d \cdot \theta_\zeta$ ($d \in \mathbb{N}$). -/
theorem rootTorsionSymbol_pow {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (d : ℕ) (hζd : (ζ ^ d) ^ m = 1 := by rw [pow_right_comm, hζ, one_pow]) :
    rootTorsionSymbol (ζ ^ d) hζd = d • rootTorsionSymbol ζ hζ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_rootTorsionSymbol_apply, LinearMap.smul_apply, AddSubmonoidClass.coe_nsmul,
    coe_rootTorsionSymbol_apply, MilnorKTheory.symbol₂_pow_left]

/-- Integer-power compatibility $\theta_{\zeta^d} = d \cdot \theta_\zeta$ ($d \in \mathbb{Z}$). -/
theorem rootTorsionSymbol_zpow {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (d : ℤ) (hζd : (ζ ^ d) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]) :
    rootTorsionSymbol (ζ ^ d) hζd = d • rootTorsionSymbol ζ hζ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_rootTorsionSymbol_apply, LinearMap.smul_apply, SetLike.val_smul,
    coe_rootTorsionSymbol_apply, MilnorKTheory.symbol₂_zpow_left]

/-- At the trivial root of unity $1 \in E^\times$, $\theta_1 = 0$. -/
@[simp]
theorem rootTorsionSymbol_one {E : Type*} [CommRing E] (m : ℕ) :
    rootTorsionSymbol (1 : Eˣ) (one_pow m) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_rootTorsionSymbol_apply, LinearMap.zero_apply, Submodule.coe_zero,
    MilnorKTheory.symbol₂_one_left]

/-- Inversion law $\theta_{\zeta^{-1}} = -\theta_\zeta$. -/
@[simp]
theorem rootTorsionSymbol_inv {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (hζi : ζ⁻¹ ^ m = 1 := by rw [inv_pow, hζ, inv_one]) :
    rootTorsionSymbol ζ⁻¹ hζi = -rootTorsionSymbol ζ hζ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_rootTorsionSymbol_apply, LinearMap.neg_apply, NegMemClass.coe_neg,
    coe_rootTorsionSymbol_apply, MilnorKTheory.symbol₂_inv_left]

/-- Steinberg kernel vanishing: $(\zeta : E) + (a : E) = 1 \implies \theta_\zeta(\log a) = 0$. -/
theorem rootTorsionSymbol_eq_zero_of_add_eq_one {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) {a : Eˣ} (h : (ζ : E) + (a : E) = 1) :
    rootTorsionSymbol ζ hζ (Additive.ofMul a) = 0 :=
  Subtype.ext ((coe_rootTorsionSymbol_ofMul ζ hζ a).trans
    (MilnorKTheory.symbol₂_eq_zero_of_add_eq_one h))

/-- Naturality of `rootTorsionSymbol` under a ring homomorphism $\varphi : E \to+* E'$. -/
theorem milnorKTwoTorsionMap_rootTorsionSymbol {E E' : Type*} [CommRing E] [CommRing E']
    (φ : E →+* E') {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1)
    (hφζ : Units.map (φ : E →* E') ζ ^ m = 1 := by rw [← map_pow, hζ, map_one]) (a : Eˣ) :
    milnorKTwoTorsionMap φ m (rootTorsionSymbol ζ hζ (Additive.ofMul a)) =
      rootTorsionSymbol (Units.map (φ : E →* E') ζ) hφζ
        (Additive.ofMul (Units.map (φ : E →* E') a)) := by
  apply Subtype.ext
  rw [coe_milnorKTwoTorsionMap_apply, coe_rootTorsionSymbol_ofMul, coe_rootTorsionSymbol_ofMul,
    MilnorKTheory.MilnorKGroup.map_symbol₂]

/-- **Twisted automorphism equivariance (natural exponent)**: if $\sigma(\zeta) = \zeta^c$, then
$\sigma_*(\theta_\zeta(\log a)) = c \cdot \theta_\zeta(\log \sigma(a)) =
\theta_\zeta(\log(\sigma(a)^c))$. -/
theorem aut_rootTorsionSymbol_nat {E : Type*} [CommRing E] (σ : E ≃+* E) {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) {c : ℕ} (hc : Units.map (σ.toRingHom : E →* E) ζ = ζ ^ c) (a : Eˣ) :
    milnorKTwoTorsionMap σ.toRingHom m (rootTorsionSymbol ζ hζ (Additive.ofMul a)) =
      c • rootTorsionSymbol ζ hζ
        (Additive.ofMul (Units.map (σ.toRingHom : E →* E) a)) ∧
    milnorKTwoTorsionMap σ.toRingHom m (rootTorsionSymbol ζ hζ (Additive.ofMul a)) =
      rootTorsionSymbol ζ hζ
        (Additive.ofMul (Units.map (σ.toRingHom : E →* E) a ^ c)) := by
  have h1 : milnorKTwoTorsionMap σ.toRingHom m (rootTorsionSymbol ζ hζ (Additive.ofMul a)) =
      c • rootTorsionSymbol ζ hζ (Additive.ofMul (Units.map (σ.toRingHom : E →* E) a)) := by
    apply Subtype.ext
    rw [coe_milnorKTwoTorsionMap_apply, coe_rootTorsionSymbol_ofMul, AddSubmonoidClass.coe_nsmul,
      coe_rootTorsionSymbol_ofMul, MilnorKTheory.MilnorKGroup.map_symbol₂, hc,
      MilnorKTheory.symbol₂_pow_left]
  refine ⟨h1, h1.trans ?_⟩
  rw [← map_nsmul, ← ofMul_pow]

/-- **Twisted automorphism equivariance (integer exponent)**: if $\sigma(\zeta) = \zeta^c$
($c \in \mathbb{Z}$), then $\sigma_*(\theta_\zeta(\log a)) = c \cdot
\theta_\zeta(\log \sigma(a))$. -/
theorem aut_rootTorsionSymbol_int {E : Type*} [CommRing E] (σ : E ≃+* E) {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) {c : ℤ} (hc : Units.map (σ.toRingHom : E →* E) ζ = ζ ^ c) (a : Eˣ) :
    milnorKTwoTorsionMap σ.toRingHom m (rootTorsionSymbol ζ hζ (Additive.ofMul a)) =
      c • rootTorsionSymbol ζ hζ
        (Additive.ofMul (Units.map (σ.toRingHom : E →* E) a)) := by
  apply Subtype.ext
  rw [coe_milnorKTwoTorsionMap_apply, coe_rootTorsionSymbol_ofMul, SetLike.val_smul,
    coe_rootTorsionSymbol_ofMul, MilnorKTheory.MilnorKGroup.map_symbol₂, hc,
    MilnorKTheory.symbol₂_zpow_left]

/-- Inclusion of $K_2^{\mathrm{M}}(E)[m] / \mathrm{im}(\theta_\zeta)$ into
$K_2^{\mathrm{M}}(E) / \mathrm{im}(\theta_\zeta)$. -/
@[expose]
noncomputable def torsionObstructionIn {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) :
    (milnorKTwoTorsion E m ⧸ LinearMap.range (rootTorsionSymbol ζ hζ)) →ₗ[ℤ]
      (MilnorKTheory.MilnorKGroup E 2 ⧸
        (LinearMap.range (rootTorsionSymbol ζ hζ)).map (milnorKTwoTorsion E m).subtype) :=
  Submodule.mapQ (LinearMap.range (rootTorsionSymbol ζ hζ))
    ((LinearMap.range (rootTorsionSymbol ζ hζ)).map (milnorKTwoTorsion E m).subtype)
    (milnorKTwoTorsion E m).subtype (Submodule.le_comap_map _ _)

/-- Multiplication by $m$ descended from $K_2^{\mathrm{M}}(E) / \mathrm{im}(\theta_\zeta)$ to
$K_2^{\mathrm{M}}(E)$. -/
@[expose]
noncomputable def mulModRootTorsionRange {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ)
    (hζ : ζ ^ m = 1) :
    (MilnorKTheory.MilnorKGroup E 2 ⧸
        (LinearMap.range (rootTorsionSymbol ζ hζ)).map (milnorKTwoTorsion E m).subtype) →ₗ[ℤ]
      MilnorKTheory.MilnorKGroup E 2 :=
  Submodule.liftQ ((LinearMap.range (rootTorsionSymbol ζ hζ)).map (milnorKTwoTorsion E m).subtype)
    (LinearMap.lsmul ℤ (MilnorKTheory.MilnorKGroup E 2) (m : ℤ)) <| by
      rintro _ ⟨x, -, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
      exact (Submodule.mem_torsionBy_iff (m : ℤ) x.1).mp x.2

/-- **Obstruction exact sequence**: $0 \to K_2^{\mathrm{M}}(E)[m] / \mathrm{im}(\theta_\zeta) \to
K_2^{\mathrm{M}}(E) / \mathrm{im}(\theta_\zeta) \xrightarrow{\overline{m \cdot}}
K_2^{\mathrm{M}}(E)$ is injective on the left and exact at the middle term. -/
theorem exact_torsionQuot_mulMod {E : Type*} [CommRing E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1) :
    Injective (torsionObstructionIn ζ hζ) ∧
      Exact (torsionObstructionIn ζ hζ) (mulModRootTorsionRange ζ hζ) := by
  constructor
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [torsionObstructionIn, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq] at hq
    rw [Submodule.Quotient.eq]
    obtain ⟨z, hz, hzeq⟩ := hq
    exact (Subtype.ext hzeq : z = x₁ - x₂) ▸ hz
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun hy ↦ ⟨Submodule.Quotient.mk ⟨y, (Submodule.mem_torsionBy_iff _ y).mpr hy⟩, rfl⟩,
      ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← hw]
    exact (Submodule.mem_torsionBy_iff (m : ℤ) x.1).mp x.2

/-- $\theta_\zeta$ is surjective onto $K_2^{\mathrm{M}}(E)[m]$ iff
$K_2^{\mathrm{M}}(E)[m] / \mathrm{im}(\theta_\zeta)$ is `Subsingleton`. -/
theorem surjective_rootTorsionSymbol_iff_subsingleton_quot {E : Type*} [CommRing E] {m : ℕ}
    (ζ : Eˣ) (hζ : ζ ^ m = 1) :
    Surjective (rootTorsionSymbol ζ hζ) ↔
      Subsingleton (milnorKTwoTorsion E m ⧸ LinearMap.range (rootTorsionSymbol ζ hζ)) := by
  rw [← LinearMap.range_eq_top, Submodule.Quotient.subsingleton_iff]

/-- **Cyclic Kummer coboundary formula**: if $\sigma$ fixes $v$ and $\sigma(\beta) = \zeta \beta$,
then $(\mathrm{id} - \sigma_*)(\{\beta^{-1}, v\}) = \{\zeta, v\}$. -/
theorem kummer_coboundary_eq_rootTorsionSymbol {E : Type*} [CommRing E] (σ : E →+* E) {m : ℕ}
    (ζ β v : Eˣ) (hζ : ζ ^ m = 1) (hσv : Units.map (σ : E →* E) v = v)
    (hσβ : Units.map (σ : E →* E) β = ζ * β) :
    MilnorKTheory.symbol₂ β⁻¹ v -
        MilnorKTheory.MilnorKGroup.map 2 σ (MilnorKTheory.symbol₂ β⁻¹ v) =
      (rootTorsionSymbol ζ hζ (Additive.ofMul v) : MilnorKTheory.MilnorKGroup E 2) := by
  rw [MilnorKTheory.MilnorKGroup.map_symbol₂, map_inv, hσβ, hσv, mul_inv_rev,
    MilnorKTheory.symbol₂_mul_left, MilnorKTheory.symbol₂_inv_left,
    MilnorKTheory.symbol₂_inv_left, coe_rootTorsionSymbol_ofMul]
  abel

/-- **Cyclic Hilbert-90 torsion criterion**: under $N \circ r = m \cdot \mathrm{id}$ and
$\ker(N) = \mathrm{im}(\mathrm{id} - \sigma_*)$, every $x \in K_2^{\mathrm{M}}(F)[m]$ satisfies
$r(x) \in \mathrm{im}(\mathrm{id} - \sigma_*)$. -/
theorem hilbert90_res_torsion_mem_range_one_sub {F E : Type*} [CommRing F] [CommRing E]
    (σ : E →+* E) {m : ℕ} (r : MilnorKTheory.MilnorKGroup F 2 →+ MilnorKTheory.MilnorKGroup E 2)
    (N : MilnorKTheory.MilnorKGroup E 2 →+ MilnorKTheory.MilnorKGroup F 2)
    (hNr : ∀ x, N (r x) = m • x)
    (hH90 : Exact (AddMonoidHom.id (MilnorKTheory.MilnorKGroup E 2) -
      MilnorKTheory.MilnorKGroup.map 2 σ) N)
    (x : milnorKTwoTorsion F m) :
    ∃ y : MilnorKTheory.MilnorKGroup E 2,
      y - MilnorKTheory.MilnorKGroup.map 2 σ y = r x.1 := by
  obtain ⟨y, hy⟩ := (hH90 (r x.1)).mp ((hNr x.1).trans (mem_milnorKTwoTorsion_iff.mp x.2))
  exact ⟨y, by simpa only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply] using hy⟩

/-- **Coprime $\Delta$-descent of torsion-symbol obstructions**: when $|\Delta| \in R^\times$ and
$S \subseteq T$ is $\Delta$-stable, $\Delta$-invariants induce $T^\Delta / (S \cap T^\Delta)
\simeqₗ[R] (T / S)^\Delta$. -/
@[expose]
noncomputable def invariantsTorsionObstructionEquiv {R Δ T : Type*} [CommRing R] [Group Δ]
    [Fintype Δ] [AddCommGroup T] [Module R T] (ρ : Representation R Δ T)
    (S : Submodule R T) (hS : ∀ δ : Δ, S ≤ S.comap (ρ δ))
    (hcard : IsUnit (Fintype.card Δ : R)) :
    (ρ.invariants ⧸ S.comap ρ.invariants.subtype) ≃ₗ[R] (ρ.quotient S hS).invariants := by
  let jMap : IntertwiningMap (ρ.subrepresentation S hS) ρ := ⟨S.subtype, fun _ ↦ rfl⟩
  let qMap : IntertwiningMap ρ (ρ.quotient S hS) := ⟨S.mkQ, fun _ ↦ rfl⟩
  have hsurj : Surjective (invariantsMap qMap) :=
    invariantsMap_surjective qMap hcard S.mkQ_surjective
  have hex : Exact (invariantsMap jMap) (invariantsMap qMap) :=
    invariantsMap_exact jMap qMap hcard
      (LinearMap.exact_iff.mpr (S.ker_mkQ.trans S.range_subtype.symm))
  have hker : LinearMap.ker (invariantsMap qMap) = S.comap ρ.invariants.subtype := by
    ext x
    rw [LinearMap.mem_ker, hex x, Submodule.mem_comap]
    exact ⟨by rintro ⟨w, rfl⟩; exact w.1.2,
      fun hxS ↦ ⟨⟨⟨x.1, hxS⟩, fun δ ↦ Subtype.ext (x.2 δ)⟩, rfl⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((invariantsMap qMap).quotKerEquivOfSurjective hsurj)

end RootOfUnityTorsionCommRing

section RootOfUnityTorsionField

/-- Over any field $E$, $\theta_\zeta(\log(-\zeta)) = 0$. -/
@[simp]
theorem rootTorsionSymbol_neg_self {E : Type*} [Field E] {m : ℕ} (ζ : Eˣ) (hζ : ζ ^ m = 1) :
    rootTorsionSymbol ζ hζ (Additive.ofMul (-ζ)) = 0 :=
  Subtype.ext ((coe_rootTorsionSymbol_ofMul ζ hζ (-ζ)).trans (MilnorKTheory.symbol₂_neg_self ζ))

/-- Over any field $E$, if $m$ is odd, the diagonal torsion symbol $\theta_\zeta(\log \zeta) = 0$.
-/
theorem rootTorsionSymbol_self_eq_zero_of_odd {E : Type*} [Field E] {m : ℕ} (hm : Odd m)
    (ζ : Eˣ) (hζ : ζ ^ m = 1) : rootTorsionSymbol ζ hζ (Additive.ofMul ζ) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  apply Subtype.ext
  rw [coe_rootTorsionSymbol_ofMul, Submodule.coe_zero]
  have hm0 : (2 * k + 1) • MilnorKTheory.symbol₂ ζ ζ = 0 :=
    nsmul_symbol₂_eq_zero_of_pow_eq_one hζ ζ
  rwa [add_nsmul, one_nsmul, mul_comm 2 k, mul_nsmul', MilnorKTheory.two_nsmul_symbol₂_self,
    nsmul_zero, zero_add] at hm0

/-- **Cyclotomic Galois equivariance of $\theta_\zeta$**: in any field extension $E/F$ with
primitive $m$-th root $\zeta \in E^\times$, every $\sigma \in \mathrm{Gal}(E/F)$ acts via the
cyclotomic character `(hζ.autToPow F σ : ZMod m).val` and preserves $\mathrm{im}(\theta_\zeta)$. -/
theorem gal_rootTorsionSymbol_autToPow {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} [NeZero m] (ζ : Eˣ)
    (hζ : IsPrimitiveRoot (ζ : E) m) (σ : E ≃ₐ[F] E) (a : Eˣ) :
    milnorKTwoTorsionMap (σ : E →+* E) m
        (rootTorsionSymbol ζ (Units.ext hζ.pow_eq_one) (Additive.ofMul a)) =
      (hζ.autToPow F σ : ZMod m).val •
        rootTorsionSymbol ζ (Units.ext hζ.pow_eq_one)
          (Additive.ofMul (Units.map (σ.toRingHom : E →* E) a)) ∧
    milnorKTwoTorsionMap (σ : E →+* E) m
        (rootTorsionSymbol ζ (Units.ext hζ.pow_eq_one) (Additive.ofMul a)) ∈
      LinearMap.range (rootTorsionSymbol ζ (Units.ext hζ.pow_eq_one)) := by
  have hc : Units.map ((σ : E →+* E) : E →* E) ζ = ζ ^ (hζ.autToPow F σ : ZMod m).val :=
    Units.ext (hζ.autToPow_spec F σ).symm
  have heq := aut_rootTorsionSymbol_nat σ.toRingEquiv ζ (Units.ext hζ.pow_eq_one) hc a
  exact ⟨heq.1, heq.2 ▸ LinearMap.mem_range_self _ _⟩

end RootOfUnityTorsionField

/-! ### 3. Concrete Witnesses and Non-Coprime Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- For every prime $p$, $|\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})| = p - 1$. -/
theorem card_gal_cyclotomicField_rat_eq {p : ℕ} (hp : p.Prime) :
    Fintype.card (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) = p - 1 := by
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  have hNeQ : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hCyc : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let eqv : (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) ≃ (ZMod p)ˣ :=
    (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).toEquiv
  rw [Fintype.card_congr eqv, ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- $(|\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})| : \mathbb{Z}/p^n\mathbb{Z})$ is a unit in
`ZMod (p ^ n)`. -/
theorem isUnit_card_gal_cyclotomicField_rat_zmod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    IsUnit ((Fintype.card (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) : ℕ) : ZMod (p ^ n)) := by
  rw [card_gal_cyclotomicField_rat_eq hp, ZMod.isUnit_iff_coprime]
  have hp1 : 1 < p := hp.one_lt
  have hcop : Nat.Coprime (p - 1) p := by
    refine Nat.coprime_comm.mp <| (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd ↦ ?_
    have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hdvd
    omega
  exact hcop.pow_right n

/-- $(|\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})| : \mathbb{Z}_p)$ is a unit in $\mathbb{Z}_p$.
-/
theorem isUnit_card_gal_cyclotomicField_rat_padicInt {p : ℕ} [Fact p.Prime] :
    IsUnit ((Fintype.card (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) : ℕ) : ℤ_[p]) := by
  rw [card_gal_cyclotomicField_rat_eq (Fact.out : p.Prime)]
  exact PadicInt.isUnit_iff.mpr PadicInt.norm_natCast_p_sub_one

/-- Concrete witness on $\mathbb{Q}$: $\theta_{-1}(\log(-1)) = \{-1, -1\} \neq 0$ in
$K_2^{\mathrm{M}}(\mathbb{Q})[2]$. -/
theorem rootTorsionSymbol_rat_neg_one_ne_zero :
    rootTorsionSymbol (-1 : ℚˣ) (by norm_num : (-1 : ℚˣ) ^ 2 = 1)
      (Additive.ofMul (-1 : ℚˣ)) ≠ 0 := by
  intro h0
  have hcoe := congrArg (Subtype.val : milnorKTwoTorsion ℚ 2 → MilnorKTheory.MilnorKGroup ℚ 2) h0
  rw [coe_rootTorsionSymbol_ofMul, Submodule.coe_zero] at hcoe
  exact MilnorKTheory.symbol₂_neg_one_ne_zero_rat hcoe

/-- Non-vacuity witness: $K_2^{\mathrm{M}}(\mathbb{Q})[2]$ is nontrivial. -/
theorem nontrivial_milnorKTwoTorsion_rat_two : Nontrivial (milnorKTwoTorsion ℚ 2) :=
  ⟨⟨rootTorsionSymbol (-1 : ℚˣ) (by norm_num) (Additive.ofMul (-1 : ℚˣ)), 0,
    rootTorsionSymbol_rat_neg_one_ne_zero⟩⟩

/-- In characteristic $p$, the group norm $N_\Delta$ of the trivial action of
$\Delta = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ on $\mathbb{Z}/p\mathbb{Z}$ vanishes. -/
theorem norm_trivial_zmod_eq_zero (p : ℕ) [NeZero p] :
    (Representation.trivial (ZMod p) (Multiplicative (ZMod p)) (ZMod p)).norm = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [norm_apply_of_mem_invariants _ (fun _ ↦ rfl), Fintype.card_multiplicative, ZMod.card,
    ZMod.natCast_self, zero_smul, LinearMap.zero_apply]

/-- Non-coprime transfer–restriction failure: on $\mathbb{Z}/p\mathbb{Z}$ with trivial
$\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$-action, $\mathrm{cor} \circ \mathrm{res} =
N_\Delta \circ \mathrm{id}$ is not bijective. -/
theorem not_bijective_cor_comp_res_zmod_prime {p : ℕ} [Fact p.Prime] :
    ¬ Bijective
      ((Representation.trivial (ZMod p) (Multiplicative (ZMod p)) (ZMod p)).norm ∘ₗ
        LinearMap.id) := by
  rw [LinearMap.comp_id, norm_trivial_zmod_eq_zero]
  exact fun hbij ↦ one_ne_zero (hbij.1 (rfl : (0 : ZMod p →ₗ[ZMod p] ZMod p) 1 =
    (0 : ZMod p →ₗ[ZMod p] ZMod p) 0))

/-- Specialization of `not_bijective_cor_comp_res_zmod_prime` to $p = 2$, $|\Delta| = 2$. -/
theorem not_bijective_cor_comp_res_zmod_two :
    ¬ Bijective
      ((Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).norm ∘ₗ
        LinearMap.id) :=
  not_bijective_cor_comp_res_zmod_prime (p := 2)

/-- Unipotent shear representation $\rho_{\mathrm{shear}}(\bar{k})(x, y) = (x + \bar{k} y, y)$ of
$\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ on $(\mathbb{Z}/p\mathbb{Z})^2$. -/
@[expose]
def shearRep (p : ℕ) :
    Representation (ZMod p) (Multiplicative (ZMod p)) (ZMod p × ZMod p) where
  toFun g :=
    { toFun v := (v.1 + Multiplicative.toAdd g * v.2, v.2)
      map_add' _ _ := Prod.ext (by dsimp; ring) rfl
      map_smul' _ _ := Prod.ext (by dsimp; ring) rfl }
  map_one' := LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by simp) rfl
  map_mul' g₁ g₂ := LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by
    change x + Multiplicative.toAdd (g₁ * g₂) * y =
      (x + Multiplicative.toAdd g₂ * y) + Multiplicative.toAdd g₁ * y
    rw [toAdd_mul]; ring) rfl

/-- Pointwise evaluation of `shearRep p`. -/
@[simp]
theorem shearRep_apply (p : ℕ) (g : Multiplicative (ZMod p)) (v : ZMod p × ZMod p) :
    shearRep p g v = (v.1 + Multiplicative.toAdd g * v.2, v.2) := rfl

/-- For every prime $p$, $M^\Delta = I_\Delta M = (\mathbb{Z}/p\mathbb{Z}) \times \{0\} \neq 0$ for
`shearRep p`. -/
theorem shearRep_invariants_eq_coinvariantsKer {p : ℕ} [Fact p.Prime] :
    (shearRep p).invariants = LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)) ∧
      Coinvariants.ker (shearRep p) = (shearRep p).invariants ∧
      (shearRep p).invariants ⊓ Coinvariants.ker (shearRep p) ≠ ⊥ := by
  have hinv : (shearRep p).invariants =
      LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)) := by
    ext ⟨x, y⟩
    rw [mem_invariants, LinearMap.mem_ker, LinearMap.snd_apply]
    refine ⟨fun h ↦ ?_, fun hy g ↦ by dsimp at hy; simp [hy]⟩
    have h1 := congrArg Prod.fst (h (Multiplicative.ofAdd 1))
    dsimp at h1; linear_combination h1
  have hker : Coinvariants.ker (shearRep p) =
      LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨⟨g, ⟨x, y⟩⟩, rfl⟩; simp
    · rintro ⟨x, y⟩ hy
      rw [LinearMap.mem_ker, LinearMap.snd_apply] at hy; subst hy
      exact Coinvariants.mem_ker_of_eq (Multiplicative.ofAdd 1) (0, x) (x, 0) (by simp)
  refine ⟨hinv, hker.trans hinv.symm, ?_⟩
  rw [hker, hinv, inf_idem]
  intro hbot
  have hmem : ((1 : ZMod p), (0 : ZMod p)) ∈
      LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)) := rfl
  rw [hbot, Submodule.mem_bot, Prod.mk_eq_zero] at hmem
  exact one_ne_zero hmem.1

/-- Non-coprime failure of $M^\Delta \xrightarrow{\sim} M_\Delta$: `invariantsToCoinvariants
(shearRep p)` vanishes identically and fails to be bijective. -/
theorem not_bijective_shearRep_invariantsToCoinvariants {p : ℕ} [Fact p.Prime] :
    invariantsToCoinvariants (shearRep p) = 0 ∧
      ¬ Bijective (invariantsToCoinvariants (shearRep p)) := by
  obtain ⟨hinv, hker, -⟩ := shearRep_invariants_eq_coinvariantsKer (p := p)
  have hzero : invariantsToCoinvariants (shearRep p) = 0 := by
    ext x
    rw [invariantsToCoinvariants_apply, LinearMap.zero_apply, Coinvariants.mk_eq_zero, hker]
    exact x.2
  refine ⟨hzero, fun hbij ↦ ?_⟩
  let u : (shearRep p).invariants := ⟨(1, 0), by rw [hinv]; rfl⟩
  exact one_ne_zero (congrArg (fun z : (shearRep p).invariants ↦ z.1.1)
    (hbij.1 (by rw [hzero]; rfl : invariantsToCoinvariants (shearRep p) u =
      invariantsToCoinvariants (shearRep p) 0)))

/-- Specialization of `not_bijective_shearRep_invariantsToCoinvariants` to $p = 2$, $|\Delta| = 2$.
-/
theorem not_bijective_shearRep_two_invariantsToCoinvariants :
    ¬ Bijective (invariantsToCoinvariants (shearRep 2)) :=
  (not_bijective_shearRep_invariantsToCoinvariants (p := 2)).2

/-- Surjective $\Delta$-intertwining projection $(\mathbb{Z}/p\mathbb{Z})^2 \twoheadrightarrow
\mathbb{Z}/p\mathbb{Z}$ onto the trivial representation. -/
@[expose]
def shearSndIntertwining (p : ℕ) :
    IntertwiningMap (shearRep p)
      (Representation.trivial (ZMod p) (Multiplicative (ZMod p)) (ZMod p)) where
  toLinearMap := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  isIntertwining' _ := rfl

/-- Non-coprime failure of right-exactness of $(-)^{\Delta}$: `shearSndIntertwining p` is
surjective on ambient modules, yet `invariantsMap (shearSndIntertwining p)` is not surjective. -/
theorem not_surjective_shearRep_invariantsMap_snd {p : ℕ} [Fact p.Prime] :
    Surjective (shearSndIntertwining p).toLinearMap ∧
      ¬ Surjective (invariantsMap (shearSndIntertwining p)) := by
  refine ⟨fun y ↦ ⟨(0, y), rfl⟩, fun hsurj ↦ ?_⟩
  obtain ⟨hinv, -, -⟩ := shearRep_invariants_eq_coinvariantsKer (p := p)
  obtain ⟨x, hx⟩ := hsurj ⟨1, fun _ ↦ rfl⟩
  have hx_mem : x.1 ∈ LinearMap.ker (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)) := hinv ▸ x.2
  have hx0 : (x.1 : ZMod p × ZMod p).2 = 0 := LinearMap.mem_ker.mp hx_mem
  exact one_ne_zero ((congrArg Subtype.val hx : (x.1 : ZMod p × ZMod p).2 = 1).symm.trans hx0)

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.SteinbergNormDescent
