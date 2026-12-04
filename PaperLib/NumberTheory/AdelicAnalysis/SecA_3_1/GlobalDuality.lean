module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalCharacters
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.StageDecomposition
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Global and $S$-Local Standard Additive Characters and Orthogonals on a Number Field

Constructs the global and $S$-local standard unitary additive characters and duality pairings on
$\mathbb{A}_F$ and $\mathbb{A}_{F,S}$ for a number field $F$, proves injectivity of the global and
$S$-local duality pairings and open-stage factorization of the global pairing, and establishes the
exact Pontryagin orthogonals $F^\perp = F$ in $\mathbb{A}_F$ and $\mathcal{O}_{F,S}^\perp$ in
$\mathbb{A}_{F,S}$.

For any finite set $S$ of finite places, $\mathcal{O}_{F,S}^\perp$ in $\mathbb{A}_{F,S}$ is the
image of $\{z \in F \mid \forall v \notin S,\,
z \in \mathfrak{D}_{F/\mathbb{Q}}^{-1}\mathcal{O}_{F_v}\}$,
so $\mathcal{O}_{F,S}^\perp = \mathcal{O}_{F,S}$ holds if and only if no finite place outside $S$
divides the absolute different $\mathfrak{D}_{F/\mathbb{Q}}$.

## Main declarations

* Single-place embeddings: `adeleSingleInfinite`, `continuous_adeleSingleInfinite`,
  `adeleSingleFinite`, `continuous_adeleSingleFinite`, `sAdeleSingleInfinite`,
  `continuous_sAdeleSingleInfinite`, `sAdeleSingleFinite`, `continuous_sAdeleSingleFinite`.
* Global character, pairing, and self-orthogonality of $F$: `globalStdAddChar`,
  `globalStdAddChar_apply`, `norm_globalStdAddChar`, `continuous_globalStdAddChar`,
  `isSmoothUnitaryAddChar_globalStdAddChar`, `globalStdAddChar_adeleSingleInfinite`,
  `globalStdAddChar_adeleSingleFinite`, `globalStdAddChar_algebraMap_eq_one`,
  `globalDualityPairing`, `globalDualityPairing_apply`, `globalDualityCharacter`,
  `continuous_globalDualityCharacter`, `globalDualityCharacter_injective`, `principalOrthoSubgroup`,
  `principalOrthoSubgroup_eq_principalSubgroup`.
* $S$-local character, stage factorization, and exact orthogonal $\mathcal{O}_{F,S}^\perp$:
  `sStdAddChar`, `sStdAddChar_apply`, `norm_sStdAddChar`, `continuous_sStdAddChar`,
  `isSmoothUnitaryAddChar_sStdAddChar`, `sStdAddChar_sAdeleSingleInfinite`,
  `sStdAddChar_sAdeleSingleFinite`, `sStdAddChar_sAdeleRingAlgebraMap_eq_one`,
  `sDualityPairing`, `sDualityPairing_apply`, `sDualityCharacter`, `continuous_sDualityCharacter`,
  `sDualityCharacter_injective`, `adeleStageProj`,
  `globalStdAddChar_mul_eq_sStdAddChar_mul_finprod`,
  `globalStdAddChar_mul_eq_sStdAddChar_of_mem_stageSubgroup`, `sIntegerOrtho`,
  `mem_sIntegerOrtho_iff`, `sIntegerOrtho_eq_sIntegerSubgroup_iff`,
  `sIntegerOrtho_eq_sIntegerSubgroup_of_contains_ramified`,
  `sIntegerOrtho_rat_eq_sIntegerSubgroup`,
  `sIntegerOrtho_ne_sIntegerSubgroup_empty_of_one_lt_natAbs_discr`,
  `sIntegerOrtho_rat_empty_eq`, `sIntegerOrtho_gaussianRationals_empty_ne`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapters 5 and 7.
-/

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField Set TauCeti
  TauCeti.GlobalNumberFields TopologicalSpace Topology ValuativeRel
open scoped ENNReal NNReal NumberField NumberField.AdeleRing NumberField.AdelicTamagawa
  Pointwise RestrictedProduct WithZero

namespace NumberField.AdelicTamagawa

section Helpers

private lemma isCompact_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact ((v.adicCompletionIntegers F).toAddSubgroup : Set (v.adicCompletion F)) :=
  isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (v.adicCompletionIntegers F)))

private lemma valued_algebraMap_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

private lemma exists_infiniteCompletion_ne_one {F : Type*} [Field F] (w : InfinitePlace F) :
    ∃ x₀ : w.Completion, localInfiniteStdAddChar w x₀ ≠ 1 :=
  let ⟨_, _, x₀, hx₀⟩ := isSmoothUnitaryAddChar_localInfiniteStdAddChar w
  ⟨x₀, hx₀⟩

private lemma exists_finiteCompletion_ne_one {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x₀ : v.adicCompletion F, localFiniteStdAddChar v x₀ ≠ 1 :=
  let ⟨x₀, _, hx₀⟩ := exists_mem_valuationBall_localFiniteStdAddChar_ne_one v
  ⟨x₀, hx₀⟩

private lemma exists_pos_nsmul_mem_of_ortho {G : Type*} [CommRing G] [TopologicalSpace G]
    [IsTopologicalRing G] (Γ A : AddSubgroup G) (ψ : AddChar G ℂ)
    (hψc : Continuous ψ) (hψn : ∀ x, ‖ψ x‖ = 1) (hΓA : Γ ≤ A)
    (hA_def : ∀ y ∈ A, ∀ γ ∈ Γ, ψ (γ * y) = 1) (hA_closed : IsClosed (A : Set G))
    (hinj : ∀ v : G, (∀ z : G, ψ (z * v) = 1) → v = 0)
    {D : Set G} (hD : IsCompact D) (hcov : ∀ a : G, ∃ γ ∈ Γ, a - γ ∈ D)
    (y : G) (hy : y ∈ A) :
    ∃ m : ℕ, 0 < m ∧ m • y ∈ Γ := by
  classical
  let ψC : G → Circle := fun a ↦ ⟨ψ a, mem_sphere_zero_iff_norm.mpr (hψn a)⟩
  have hψC_cont : Continuous ψC := hψc.subtype_mk _
  have hsub : D ×ˢ ({0} : Set G) ⊆
      (fun p : G × G ↦ ψC (p.1 * p.2)) ⁻¹' Circle.centeredArc (Real.pi / 2) := by
    rintro ⟨a, v⟩ ⟨_, hv⟩
    change v ∈ ({0} : Set G) at hv
    rw [Set.mem_singleton_iff.mp hv]
    change ψC (a * 0) ∈ Circle.centeredArc (Real.pi / 2)
    have h0 : ψC (a * 0) = 1 := Subtype.ext (by simp [ψC])
    rw [h0]
    exact (Circle.mem_centeredArc (by linarith [Real.pi_pos])).mpr (by simp [Real.pi_pos])
  obtain ⟨_, V, _, hV_open, hDU, h0V, hUV⟩ := generalized_tube_lemma hD isCompact_singleton
    ((Circle.isOpen_centeredArc (Real.pi / 2)).preimage
      (hψC_cont.comp (continuous_fst.mul continuous_snd))) hsub
  have hV_disc : ∀ v ∈ V ∩ (A : Set G), v = 0 := by
    rintro v ⟨hvV, hvA⟩
    refine hinj v fun z ↦ ?_
    have hpow : ∀ n : ℕ, (ψC (z * v)) ^ n ∈ Circle.centeredArc (Real.pi / 2) := by
      intro n
      obtain ⟨γ, hγ, haγ⟩ := hcov (n • z)
      have hnz : (n • z) * v = n • (z * v) := by simp [nsmul_eq_mul, mul_assoc]
      have hdiff : ψ ((n • z - γ) * v) = ψ (z * v) ^ n := by
        rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
          hA_def v hvA γ hγ, inv_one, mul_one, hnz, ψ.map_nsmul_eq_pow]
      have harc : ψC ((n • z - γ) * v) ∈ Circle.centeredArc (Real.pi / 2) :=
        hUV (Set.mk_mem_prod (hDU haγ) hvV)
      have hceq : ψC ((n • z - γ) * v) = ψC (z * v) ^ n :=
        Subtype.ext (by rw [Circle.coe_pow]; exact hdiff)
      exact hceq ▸ harc
    exact congrArg (Subtype.val : Circle → ℂ)
      (Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ hpow n)
  have _ : DiscreteTopology A := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    convert hV_open.preimage continuous_subtype_val
    ext ⟨v, hvA⟩
    exact ⟨fun h ↦ by simpa [Set.mem_singleton_iff.mp h] using h0V,
      fun h ↦ Subtype.ext (hV_disc v ⟨h, hvA⟩)⟩
  have hc : IsCompact ((A : Set G) ∩ D) := hD.inter_left hA_closed
  let K_sub : Set A := Subtype.val ⁻¹' D
  have hK_img : (Subtype.val : A → G) '' K_sub = (A : Set G) ∩ D := by
    ext x
    exact ⟨fun ⟨⟨u, huA⟩, huD, hux⟩ ↦ hux ▸ ⟨huA, huD⟩,
      fun ⟨hxA, hxD⟩ ↦ ⟨⟨x, hxA⟩, hxD, rfl⟩⟩
  have hK_comp : IsCompact K_sub :=
    IsInducing.subtypeVal.isCompact_iff.mpr (hK_img.symm ▸ hc)
  have _ : CompactSpace K_sub := isCompact_iff_compactSpace.mp hK_comp
  have _ : DiscreteTopology K_sub := IsEmbedding.subtypeVal.discreteTopology
  have _ : Finite K_sub := finite_of_compact_of_discrete
  have hK_fin : K_sub.Finite := Set.toFinite K_sub
  let AD : Set G := (A : Set G) ∩ D
  have hfin : AD.Finite := by
    rw [show AD = (A : Set G) ∩ D from rfl, ← hK_img]
    exact hK_fin.image (Subtype.val : A → G)
  let f : ℕ → AD := fun n ↦
    let γ := (hcov (n • y)).choose
    have hγ := (hcov (n • y)).choose_spec
    ⟨n • y - γ, ⟨sub_mem (A.nsmul_mem hy n) (hΓA hγ.1), hγ.2⟩⟩
  have _ : Finite AD := hfin.to_subtype
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let γi := (hcov (i • y)).choose
  let γj := (hcov (j • y)).choose
  have hγi := (hcov (i • y)).choose_spec.1
  have hγj := (hcov (j • y)).choose_spec.1
  have hval : i • y - γi = j • y - γj := congrArg (Subtype.val : AD → G) hfeq
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hsub' : (j - i) • y = γj - γi := by
    rw [sub_nsmul y hlt.le]; exact eq_sub_of_add_eq (by linear_combination -hval)
  rw [hsub']; exact Γ.sub_mem hγj hγi

end Helpers

@[expose] public section

section GlobalAndSLocalCharacters

variable (F : Type*) [Field F] [NumberField F]

/-- Additive single-place embedding of an Archimedean completion $F_w$ into $\mathbb{A}_F$. -/
noncomputable def adeleSingleInfinite (w : InfinitePlace F) : w.Completion →+ 𝔸[F] :=
  let _ := Classical.decEq (InfinitePlace F)
  { toFun := fun x ↦ (Pi.single w x, 0)
    map_zero' := Prod.ext (by simp) rfl
    map_add' := fun x y ↦ Prod.ext (by rw [Pi.single_add]; rfl)
      (show (0 : 𝔸ᶠ[F]) = 0 + 0 from (add_zero 0).symm) }

@[simp] theorem adeleSingleInfinite_fst_same (w : InfinitePlace F) (x : w.Completion) :
    (adeleSingleInfinite F w x).1 w = x := by
  let _ := Classical.decEq (InfinitePlace F)
  change Pi.single w x w = x
  exact Pi.single_eq_same w x

/-- At $w' \neq w$, the $w'$-coordinate of `adeleSingleInfinite F w x` vanishes. -/
theorem adeleSingleInfinite_fst_of_ne {w w' : InfinitePlace F} (h : w' ≠ w) (x : w.Completion) :
    (adeleSingleInfinite F w x).1 w' = 0 := by
  let _ := Classical.decEq (InfinitePlace F)
  change Pi.single w x w' = 0
  exact Pi.single_eq_of_ne h x

@[simp] theorem adeleSingleInfinite_snd (w : InfinitePlace F) (x : w.Completion) :
    (adeleSingleInfinite F w x).2 = 0 := rfl

/-- `adeleSingleInfinite F w` is continuous. -/
@[continuity, fun_prop] theorem continuous_adeleSingleInfinite (w : InfinitePlace F) :
    Continuous (adeleSingleInfinite F w) := by
  refine (continuous_pi fun w' ↦ ?_).prodMk continuous_const
  by_cases h : w' = w
  · subst h
    exact continuous_id.congr fun a ↦ (adeleSingleInfinite_fst_same F w' a).symm
  · exact (continuous_const : Continuous fun _ : w.Completion ↦ (0 : w'.Completion)).congr
      fun a ↦ (adeleSingleInfinite_fst_of_ne F h a).symm

/-- Additive single-place embedding of a non-Archimedean completion $F_v$ into $\mathbb{A}_F$. -/
noncomputable def adeleSingleFinite (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F →+ 𝔸[F] :=
  let _ := Classical.decEq (HeightOneSpectrum (𝓞 F))
  { toFun := fun x ↦
      (0, ⟨Pi.single v x, Filter.eventually_cofinite.mpr <|
        (Set.finite_singleton v).subset fun v' hv' ↦ by
          by_contra hne
          have hne' : v' ≠ v := hne
          change Pi.single v x v' ∉ (v'.adicCompletionIntegers F : Set (v'.adicCompletion F)) at hv'
          rw [Pi.single_eq_of_ne hne'] at hv'
          exact hv' (zero_mem _)⟩)
    map_zero' := Prod.ext rfl (DFunLike.ext _ _ fun v' ↦ by
      change Pi.single v (0 : v.adicCompletion F) v' = 0; simp)
    map_add' := fun x y ↦ Prod.ext (show (0 : F∞) = 0 + 0 from (add_zero 0).symm)
      (DFunLike.ext _ _ fun v' ↦ by
        change Pi.single v (x + y) v' = Pi.single v x v' + Pi.single v y v'
        rw [Pi.single_add]; rfl) }

@[simp] theorem adeleSingleFinite_fst (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (adeleSingleFinite F v x).1 = 0 := rfl

@[simp] theorem adeleSingleFinite_snd_same (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (adeleSingleFinite F v x).2 v = x := by
  let _ := Classical.decEq (HeightOneSpectrum (𝓞 F))
  change Pi.single v x v = x
  exact Pi.single_eq_same v x

/-- At $v' \neq v$, the $v'$-coordinate of `adeleSingleFinite F v x` vanishes. -/
theorem adeleSingleFinite_snd_of_ne {v v' : HeightOneSpectrum (𝓞 F)} (h : v' ≠ v)
    (x : v.adicCompletion F) :
    (adeleSingleFinite F v x).2 v' = 0 := by
  let _ := Classical.decEq (HeightOneSpectrum (𝓞 F))
  change Pi.single v x v' = 0
  exact Pi.single_eq_of_ne h x

/-- `adeleSingleFinite F v` is continuous. -/
@[continuity, fun_prop] theorem continuous_adeleSingleFinite (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (adeleSingleFinite F v) := by
  classical
  let s : Finset (HeightOneSpectrum (𝓞 F)) := {v}
  let g : v.adicCompletion F →
      FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (s : Set (HeightOneSpectrum (𝓞 F))) :=
    fun x ↦ ⟨(adeleSingleFinite F v x).2, FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v' hv' ↦ by
      have hne : v' ≠ v := fun h ↦ hv' (by simp [s, h])
      rw [adeleSingleFinite_snd_of_ne F hne]
      exact zero_mem _⟩
  have hg : Continuous g := by
    refine (FiniteAdeleRing.isEmbedding_coe_sIntegralAdeles (R := 𝓞 F) (K := F)
      (S := (s : Set (HeightOneSpectrum (𝓞 F)))) s.finite_toSet).continuous_iff.mpr ?_
    refine continuous_pi fun v' ↦ ?_
    by_cases hv' : v' = v
    · subst hv'
      exact continuous_id.congr fun x ↦ (adeleSingleFinite_snd_same F v' x).symm
    · exact (continuous_const : Continuous fun _ : v.adicCompletion F ↦
        (0 : v'.adicCompletion F)).congr fun x ↦ (adeleSingleFinite_snd_of_ne F hv' x).symm
  exact continuous_const.prodMk (continuous_subtype_val.comp hg)

/-- Additive single-place embedding of an Archimedean completion $F_w$ into $\mathbb{A}_{F,S}$. -/
noncomputable def sAdeleSingleInfinite (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) : w.Completion →+ sAdeleRing F S :=
  let _ := Classical.decEq (InfinitePlace F)
  { toFun := fun x ↦ (Pi.single w x, 0)
    map_zero' := Prod.ext (by simp) rfl
    map_add' := fun x y ↦ Prod.ext (by rw [Pi.single_add]; rfl) (by simp) }

@[simp] theorem sAdeleSingleInfinite_fst_same (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) (x : w.Completion) :
    (sAdeleSingleInfinite F S w x).1 w = x := by
  let _ := Classical.decEq (InfinitePlace F)
  change Pi.single w x w = x
  exact Pi.single_eq_same w x

/-- At $w' \neq w$, the $w'$-coordinate of `sAdeleSingleInfinite F S w x` vanishes. -/
theorem sAdeleSingleInfinite_fst_of_ne (S : Finset (HeightOneSpectrum (𝓞 F)))
    {w w' : InfinitePlace F} (h : w' ≠ w) (x : w.Completion) :
    (sAdeleSingleInfinite F S w x).1 w' = 0 := by
  let _ := Classical.decEq (InfinitePlace F)
  change Pi.single w x w' = 0
  exact Pi.single_eq_of_ne h x

@[simp] theorem sAdeleSingleInfinite_snd (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) (x : w.Completion) :
    (sAdeleSingleInfinite F S w x).2 = 0 := rfl

/-- `sAdeleSingleInfinite F S w` is continuous. -/
@[continuity, fun_prop] theorem continuous_sAdeleSingleInfinite
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w : InfinitePlace F) :
    Continuous (sAdeleSingleInfinite F S w) := by
  refine (continuous_pi fun w' ↦ ?_).prodMk continuous_const
  by_cases h : w' = w
  · subst h
    exact continuous_id.congr fun a ↦ (sAdeleSingleInfinite_fst_same F S w' a).symm
  · exact (continuous_const : Continuous fun _ : w.Completion ↦ (0 : w'.Completion)).congr
      fun a ↦ (sAdeleSingleInfinite_fst_of_ne F S h a).symm

/-- Additive single-place embedding of a non-Archimedean completion $F_v$ ($v \in S$) into
$\mathbb{A}_{F,S}$. -/
noncomputable def sAdeleSingleFinite (S : Finset (HeightOneSpectrum (𝓞 F))) (v : S) :
    v.1.adicCompletion F →+ sAdeleRing F S :=
  let _ := Classical.decEq S
  { toFun := fun x ↦ (0, Pi.single v x)
    map_zero' := Prod.ext rfl (by simp)
    map_add' := fun x y ↦ Prod.ext (show (0 : F∞) = 0 + 0 from (add_zero 0).symm)
      (by rw [Pi.single_add]; rfl) }

@[simp] theorem sAdeleSingleFinite_fst (S : Finset (HeightOneSpectrum (𝓞 F))) (v : S)
    (x : v.1.adicCompletion F) :
    (sAdeleSingleFinite F S v x).1 = 0 := rfl

@[simp] theorem sAdeleSingleFinite_snd_same (S : Finset (HeightOneSpectrum (𝓞 F))) (v : S)
    (x : v.1.adicCompletion F) :
    (sAdeleSingleFinite F S v x).2 v = x := by
  let _ := Classical.decEq S
  change Pi.single (M := fun u : S ↦ u.1.adicCompletion F) v x v = x
  exact Pi.single_eq_same (M := fun u : S ↦ u.1.adicCompletion F) v x

/-- At $v' \neq v$ in $S$, the $v'$-coordinate of `sAdeleSingleFinite F S v x` vanishes. -/
theorem sAdeleSingleFinite_snd_of_ne (S : Finset (HeightOneSpectrum (𝓞 F))) {v v' : S}
    (h : v' ≠ v) (x : v.1.adicCompletion F) :
    (sAdeleSingleFinite F S v x).2 v' = 0 := by
  let _ := Classical.decEq S
  change Pi.single (M := fun u : S ↦ u.1.adicCompletion F) v x v' = 0
  exact Pi.single_eq_of_ne (M := fun u : S ↦ u.1.adicCompletion F) h x

/-- `sAdeleSingleFinite F S v` is continuous. -/
@[continuity, fun_prop] theorem continuous_sAdeleSingleFinite
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : S) :
    Continuous (sAdeleSingleFinite F S v) := by
  refine continuous_const.prodMk (continuous_pi fun v' ↦ ?_)
  by_cases h : v' = v
  · subst h
    exact continuous_id.congr fun a ↦ (sAdeleSingleFinite_snd_same F S v' a).symm
  · exact (continuous_const : Continuous fun _ : v.1.adicCompletion F ↦
      (0 : v'.1.adicCompletion F)).congr fun a ↦ (sAdeleSingleFinite_snd_of_ne F S h a).symm

/-- The canonical global standard unitary additive character
$\psi_F : \mathbb{A}_F \to \mathbb{C}^\times$, defined as the product over all places of the
standard local additive characters. -/
noncomputable def globalStdAddChar : AddChar 𝔸[F] ℂ where
  toFun a :=
    (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (a.2 v)
  map_zero_eq_one' := by
    change (∏ w : InfinitePlace F, localInfiniteStdAddChar w 0) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v 0) = 1
    simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' a b := by
    have hfin (x : FiniteAdeleRing (𝓞 F) F) :
        ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
          localFiniteStdAddChar v (x v) = 1 := by
      filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x] with v hv
      exact localFiniteStdAddChar_eq_one_of_mem_integers v hv
    have h1 : (∏ w : InfinitePlace F, localInfiniteStdAddChar w ((a + b).1 w)) =
        (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
          ∏ w : InfinitePlace F, localInfiniteStdAddChar w (b.1 w) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ ↦ AddChar.map_add_eq_mul _ _ _
    have h2 : (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v ((a + b).2 v)) =
        (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (a.2 v)) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (b.2 v) := by
      rw [← finprod_mul_distrib (hfin a.2) (hfin b.2)]
      exact finprod_congr fun v ↦ AddChar.map_add_eq_mul _ _ _
    rw [h1, h2]
    ring

/-- Explicit placewise product formula for `globalStdAddChar F`. -/
theorem globalStdAddChar_apply (a : 𝔸[F]) :
    globalStdAddChar F a =
      (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (a.2 v) := rfl

@[simp] theorem norm_globalStdAddChar (a : 𝔸[F]) : ‖globalStdAddChar F a‖ = 1 := by
  classical
  have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      localFiniteStdAddChar v (a.2 v)).Finite :=
    Filter.eventually_cofinite.mp <| by
      filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers a.2] with v hv
      exact localFiniteStdAddChar_eq_one_of_mem_integers v hv
  rw [globalStdAddChar_apply, norm_mul, norm_prod,
    finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
      fun _ hv ↦ hfin.mem_toFinset.mpr hv, norm_prod]
  simp [norm_localInfiniteStdAddChar, norm_localFiniteStdAddChar]

/-- At an Archimedean single-place embedding, `globalStdAddChar F` restricts to
`localInfiniteStdAddChar w`. -/
@[simp] theorem globalStdAddChar_adeleSingleInfinite (w : InfinitePlace F) (x : w.Completion) :
    globalStdAddChar F (adeleSingleInfinite F w x) = localInfiniteStdAddChar w x := by
  classical
  rw [globalStdAddChar_apply,
    Finset.prod_eq_single w
      (fun w' _ hw' ↦ by rw [adeleSingleInfinite_fst_of_ne F hw', AddChar.map_zero_eq_one])
      (fun hw ↦ (hw (Finset.mem_univ w)).elim),
    adeleSingleInfinite_fst_same,
    finprod_eq_one_of_forall_eq_one (fun v ↦ by
      rw [adeleSingleInfinite_snd, FiniteAdeleRing.zero_apply, AddChar.map_zero_eq_one]),
    mul_one]

/-- At a non-Archimedean single-place embedding, `globalStdAddChar F` restricts to
`localFiniteStdAddChar v`. -/
@[simp] theorem globalStdAddChar_adeleSingleFinite (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) :
    globalStdAddChar F (adeleSingleFinite F v x) = localFiniteStdAddChar v x := by
  classical
  rw [globalStdAddChar_apply,
    Finset.prod_eq_one (fun w _ ↦ by
      rw [adeleSingleFinite_fst]; exact AddChar.map_zero_eq_one _),
    one_mul,
    finprod_eq_single _ v fun v' hv' ↦ by
      rw [adeleSingleFinite_snd_of_ne F hv', AddChar.map_zero_eq_one],
    adeleSingleFinite_snd_same]

/-- The global standard additive character `globalStdAddChar F` is continuous on $\mathbb{A}_F$. -/
@[continuity, fun_prop] theorem continuous_globalStdAddChar :
    Continuous (globalStdAddChar F) := by
  have hfin_cont : Continuous fun b : FiniteAdeleRing (𝓞 F) F ↦
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (b v) := by
    refine continuous_iff_continuousAt.mpr fun b₀ ↦ ?_
    let S₀ : Finset (HeightOneSpectrum (𝓞 F)) :=
      (FiniteAdeleRing.finite_valued_one_lt b₀).toFinset
    let W : Set (FiniteAdeleRing (𝓞 F) F) :=
      (FiniteAdeleRing.sIntegralAdeles (𝓞 F) F (S₀ : Set (HeightOneSpectrum (𝓞 F))) :
        Set (FiniteAdeleRing (𝓞 F) F))
    have hW_open : IsOpen W :=
      FiniteAdeleRing.isOpen_sIntegralAdeles (𝓞 F) F (S₀ : Set (HeightOneSpectrum (𝓞 F)))
    have hb₀W : b₀ ∈ W := FiniteAdeleRing.mem_sIntegralAdeles.mpr fun v hv ↦ by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_contra hnot
      have hlt : 1 < Valued.v (b₀ v) := not_le.mp hnot
      exact hv (Finset.mem_coe.mpr ((FiniteAdeleRing.finite_valued_one_lt b₀).mem_toFinset.mpr hlt))
    have h_eq : ∀ b ∈ W,
        (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteStdAddChar v (b v)) =
          ∏ v ∈ S₀, localFiniteStdAddChar v (b v) := fun b hb ↦
      finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
        by_contra hnot
        exact hv (localFiniteStdAddChar_eq_one_of_mem_integers v
          (FiniteAdeleRing.mem_sIntegralAdeles.mp hb v hnot))
    have hprod_cont : Continuous fun b : FiniteAdeleRing (𝓞 F) F ↦
        ∏ v ∈ S₀, localFiniteStdAddChar v (b v) :=
      continuous_finsetProd S₀ fun v _ ↦
        (continuous_localFiniteStdAddChar v).comp (RestrictedProduct.continuous_eval v)
    exact hprod_cont.continuousAt.congr
      (Filter.eventually_of_mem (hW_open.mem_nhds hb₀W) fun b hb ↦ (h_eq b hb).symm)
  have hinf_cont : Continuous fun b : InfiniteAdeleRing F ↦
      ∏ w : InfinitePlace F, localInfiniteStdAddChar w (b w) :=
    continuous_finsetProd Finset.univ fun w _ ↦
      (continuous_localInfiniteStdAddChar w).comp (continuous_apply w)
  exact (hinf_cont.comp continuous_fst).mul (hfin_cont.comp continuous_snd)

/-- `globalStdAddChar F` is a smooth nontrivial unitary additive character of $\mathbb{A}_F$. -/
theorem isSmoothUnitaryAddChar_globalStdAddChar :
    IsSmoothUnitaryAddChar (globalStdAddChar F) := by
  let w0 : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  obtain ⟨x₀, hx₀⟩ := exists_infiniteCompletion_ne_one w0
  refine ⟨continuous_globalStdAddChar F, norm_globalStdAddChar F, adeleSingleInfinite F w0 x₀, ?_⟩
  rwa [globalStdAddChar_adeleSingleInfinite]

/-- **Global triviality on principal adeles:** `globalStdAddChar F` vanishes identically (takes
value $1$) on $F \subset \mathbb{A}_F$. -/
@[simp] theorem globalStdAddChar_algebraMap_eq_one (x : F) :
    globalStdAddChar F (algebraMap F 𝔸[F] x) = 1 :=
  prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar x

/-- The global Pontryagin self-duality pairing $(x, y) \mapsto \psi_F(x y)$ on $\mathbb{A}_F$. -/
noncomputable def globalDualityPairing (x y : 𝔸[F]) : ℂ :=
  globalStdAddChar F (x * y)

/-- Pointwise evaluation formula for `globalDualityPairing F`. -/
theorem globalDualityPairing_apply (x y : 𝔸[F]) :
    globalDualityPairing F x y = globalStdAddChar F (x * y) := rfl

/-- The canonical global Pontryagin duality homomorphism
$\mathbb{A}_F \to \widehat{\mathbb{A}_F}$ sending $x$ to $y \mapsto \psi_F(x y)$. -/
noncomputable def globalDualityCharacter :
    Multiplicative 𝔸[F] →* PontryaginDual (Multiplicative 𝔸[F]) where
  toFun x :=
    { toFun := fun y ↦ ⟨globalStdAddChar F (x.toAdd * y.toAdd),
        mem_sphere_zero_iff_norm.mpr (norm_globalStdAddChar F _)⟩
      map_one' := Subtype.ext (by simp [AddChar.map_zero_eq_one])
      map_mul' := fun y z ↦ Subtype.ext (by
        change globalStdAddChar F (x.toAdd * (y.toAdd + z.toAdd)) = _
        rw [mul_add, AddChar.map_add_eq_mul]; rfl)
      continuous_toFun :=
        ((continuous_globalStdAddChar F).comp
          (continuous_const.mul continuous_toAdd)).subtype_mk _ }
  map_one' := PontryaginDual.ext fun y ↦ Subtype.ext
    (show globalStdAddChar F (0 * y.toAdd) = 1 by rw [zero_mul, AddChar.map_zero_eq_one])
  map_mul' x₁ x₂ := PontryaginDual.ext fun y ↦ Subtype.ext (by
    change globalStdAddChar F ((x₁.toAdd + x₂.toAdd) * y.toAdd) =
      globalStdAddChar F (x₁.toAdd * y.toAdd) * globalStdAddChar F (x₂.toAdd * y.toAdd)
    rw [add_mul, AddChar.map_add_eq_mul])

@[simp] theorem coe_globalDualityCharacter_apply (x y : Multiplicative 𝔸[F]) :
    (globalDualityCharacter F x y : ℂ) = globalStdAddChar F (x.toAdd * y.toAdd) := rfl

/-- The global Pontryagin duality map `globalDualityCharacter F` is continuous. -/
@[continuity, fun_prop] theorem continuous_globalDualityCharacter :
    Continuous (globalDualityCharacter F) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    ((continuous_globalStdAddChar F).comp
      ((continuous_toAdd.comp continuous_fst).mul
        (continuous_toAdd.comp continuous_snd))).subtype_mk _

private lemma eq_zero_of_forall_globalStdAddChar_mul_eq_one {v : 𝔸[F]}
    (hzero : ∀ z : 𝔸[F], globalStdAddChar F (z * v) = 1) : v = 0 := by
  have h1 : v.1 = 0 := funext fun w ↦ by
    by_contra hne
    have hne' : v.1 w ≠ 0 := hne
    obtain ⟨u₀, hu₀⟩ := exists_infiniteCompletion_ne_one w
    have h := hzero (adeleSingleInfinite F w (u₀ * (v.1 w)⁻¹))
    have hprod : adeleSingleInfinite F w (u₀ * (v.1 w)⁻¹) * v =
        adeleSingleInfinite F w u₀ := by
      refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
      · change (adeleSingleInfinite F w (u₀ * (v.1 w)⁻¹)).1 w' * v.1 w' =
          (adeleSingleInfinite F w u₀).1 w'
        by_cases hw : w' = w
        · subst hw; simp [mul_assoc, inv_mul_cancel₀ hne']
        · simp [adeleSingleInfinite_fst_of_ne F hw]
      · change ((adeleSingleInfinite F w (u₀ * (v.1 w)⁻¹)).2 * v.2) v' =
          (adeleSingleInfinite F w u₀).2 v'
        simp
    rw [hprod, globalStdAddChar_adeleSingleInfinite] at h
    exact hu₀ h
  have h2 : v.2 = 0 := DFunLike.ext _ _ fun v₀ ↦ by
    by_contra hne
    have hne' : v.2 v₀ ≠ 0 := hne
    obtain ⟨u₀, hu₀⟩ := exists_finiteCompletion_ne_one v₀
    have h := hzero (adeleSingleFinite F v₀ (u₀ * (v.2 v₀)⁻¹))
    have hprod : adeleSingleFinite F v₀ (u₀ * (v.2 v₀)⁻¹) * v =
        adeleSingleFinite F v₀ u₀ := by
      refine Prod.ext (funext fun w' ↦ ?_) (DFunLike.ext _ _ fun v' ↦ ?_)
      · change (adeleSingleFinite F v₀ (u₀ * (v.2 v₀)⁻¹)).1 w' * v.1 w' =
          (adeleSingleFinite F v₀ u₀).1 w'
        rw [adeleSingleFinite_fst, adeleSingleFinite_fst]
        exact zero_mul (v.1 w')
      · change (adeleSingleFinite F v₀ (u₀ * (v.2 v₀)⁻¹)).2 v' * v.2 v' =
          (adeleSingleFinite F v₀ u₀).2 v'
        by_cases hv : v' = v₀
        · subst hv; simp [mul_assoc, inv_mul_cancel₀ hne']
        · simp [adeleSingleFinite_snd_of_ne F hv]
    rw [hprod, globalStdAddChar_adeleSingleFinite] at h
    exact hu₀ h
  exact Prod.ext h1 h2

/-- **Injectivity of the global duality pairing:** if $\psi_F(x y) = 1$ for all
$y \in \mathbb{A}_F$, then $x = 0$. -/
theorem globalDualityCharacter_injective :
    Function.Injective (globalDualityCharacter F) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine Multiplicative.toAdd.injective ?_
  change x.toAdd = 0
  exact eq_zero_of_forall_globalStdAddChar_mul_eq_one F fun z ↦ by
    rw [mul_comm]
    exact congrArg (Subtype.val : Circle → ℂ) (DFunLike.congr_fun hx (Multiplicative.ofAdd z))

/-- The orthogonal subgroup $F^\perp =
\{y \in \mathbb{A}_F \mid \forall x \in F,\, \psi_F(xy) = 1\}$ of principal adeles under the global
duality pairing. -/
noncomputable def principalOrthoSubgroup : AddSubgroup 𝔸[F] where
  carrier := {y : 𝔸[F] | ∀ x : F, globalStdAddChar F (algebraMap F 𝔸[F] x * y) = 1}
  zero_mem' x := by simp [AddChar.map_zero_eq_one]
  add_mem' ha hb x := by rw [mul_add, AddChar.map_add_eq_mul, ha x, hb x, mul_one]
  neg_mem' ha x := by rw [mul_neg, AddChar.map_neg_eq_inv, ha x, inv_one]

@[simp] theorem mem_principalOrthoSubgroup_iff (y : 𝔸[F]) :
    y ∈ principalOrthoSubgroup F ↔
      ∀ x : F, globalStdAddChar F (algebraMap F 𝔸[F] x * y) = 1 := Iff.rfl

/-- **Self-orthogonality of $F$ in $\mathbb{A}_F$:** $F^\perp = F$ under the global standard
additive duality pairing. -/
theorem principalOrthoSubgroup_eq_principalSubgroup :
    principalOrthoSubgroup F = AdeleRing.principalSubgroup (𝓞 F) F := by
  classical
  have hle : AdeleRing.principalSubgroup (𝓞 F) F ≤ principalOrthoSubgroup F := by
    rintro _ ⟨z, rfl⟩ x
    rw [← map_mul, globalStdAddChar_algebraMap_eq_one]
  refine le_antisymm ?_ hle
  have hclosed : IsClosed (principalOrthoSubgroup F : Set 𝔸[F]) := by
    have heq : (principalOrthoSubgroup F : Set 𝔸[F]) =
        ⋂ x : F, {y : 𝔸[F] | globalStdAddChar F (algebraMap F 𝔸[F] x * y) = 1} := by
      ext y; simp [mem_principalOrthoSubgroup_iff]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_singleton.preimage
      ((continuous_globalStdAddChar F).comp (continuous_const.mul continuous_id))
  let b := mixedEmbedding.latticeBasis F
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let D : Set 𝔸[F] :=
    (e.symm '' parallelepiped b) ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F])
  have hD_comp : IsCompact D :=
    (b.parallelepiped.isCompact.image
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)).prod
      FiniteAdeleRing.isCompact_integralAdeles
  have hcov : ∀ a : 𝔸[F], ∃ γ ∈ AdeleRing.principalSubgroup (𝓞 F) F, a - γ ∈ D := by
    intro a
    obtain ⟨x, hx, -⟩ := existsUnique_sub_algebraMap_mem_adeleFundamentalDomain F a
    rw [adeleFundamentalDomain_def] at hx
    refine ⟨algebraMap F 𝔸[F] x, ⟨x, rfl⟩, ?_, hx.2⟩
    refine ⟨e (a.1 - algebraMap F F∞ x), ?_, e.symm_apply_apply _⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b (by
      have hinf : InfiniteAdeleRing.homeomorphMixedSpace F (a.1 - algebraMap F F∞ x) ∈
          ZSpan.fundamentalDomain b := hx.1
      simpa [e] using hinf)
  intro y hy
  obtain ⟨m, hm, x, hx⟩ := exists_pos_nsmul_mem_of_ortho (AdeleRing.principalSubgroup (𝓞 F) F)
    (principalOrthoSubgroup F) (globalStdAddChar F) (continuous_globalStdAddChar F)
    (norm_globalStdAddChar F) hle (fun _ hy' _ ⟨x, hx⟩ ↦ hx ▸ hy' x) hclosed
    (fun _ hzero ↦ eq_zero_of_forall_globalStdAddChar_mul_eq_one F hzero) hD_comp hcov y hy
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨x / (m : F), ?_⟩
  have hmul : algebraMap F 𝔸[F] (m : F) * y = algebraMap F 𝔸[F] x := by
    simpa [nsmul_eq_mul, Algebra.smul_def] using hx.symm
  calc
    algebraMap F 𝔸[F] (x / (m : F)) =
        algebraMap F 𝔸[F] (m : F)⁻¹ * algebraMap F 𝔸[F] x := by rw [div_eq_inv_mul, map_mul]
    _ = algebraMap F 𝔸[F] (m : F)⁻¹ * (algebraMap F 𝔸[F] (m : F) * y) := by rw [hmul]
    _ = y := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]

section SLocalDuality

variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The canonical $S$-local standard unitary additive character
$\psi_{F,S} : \mathbb{A}_{F,S} \to \mathbb{C}^\times$. -/
noncomputable def sStdAddChar : AddChar (sAdeleRing F S) ℂ where
  toFun a :=
    (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
      ∏ v : S, localFiniteStdAddChar v.1 (a.2 v)
  map_zero_eq_one' := by
    change (∏ w : InfinitePlace F, localInfiniteStdAddChar w 0) *
      (∏ v : S, localFiniteStdAddChar v.1 0) = 1
    simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' a b := by
    have h1 : (∏ w : InfinitePlace F, localInfiniteStdAddChar w ((a + b).1 w)) =
        (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
          ∏ w : InfinitePlace F, localInfiniteStdAddChar w (b.1 w) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ ↦ AddChar.map_add_eq_mul _ _ _
    have h2 : (∏ v : S, localFiniteStdAddChar v.1 ((a + b).2 v)) =
        (∏ v : S, localFiniteStdAddChar v.1 (a.2 v)) *
          ∏ v : S, localFiniteStdAddChar v.1 (b.2 v) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ ↦ AddChar.map_add_eq_mul _ _ _
    rw [h1, h2]
    ring

/-- Explicit placewise product formula for `sStdAddChar F S`. -/
theorem sStdAddChar_apply (a : sAdeleRing F S) :
    sStdAddChar F S a =
      (∏ w : InfinitePlace F, localInfiniteStdAddChar w (a.1 w)) *
        ∏ v : S, localFiniteStdAddChar v.1 (a.2 v) := rfl

@[simp] theorem norm_sStdAddChar (a : sAdeleRing F S) : ‖sStdAddChar F S a‖ = 1 := by
  rw [sStdAddChar_apply, norm_mul, norm_prod, norm_prod]
  simp [norm_localInfiniteStdAddChar, norm_localFiniteStdAddChar]

@[simp] theorem sStdAddChar_sAdeleSingleInfinite (w : InfinitePlace F) (x : w.Completion) :
    sStdAddChar F S (sAdeleSingleInfinite F S w x) = localInfiniteStdAddChar w x := by
  classical
  rw [sStdAddChar_apply,
    Finset.prod_eq_single w
      (fun w' _ hw' ↦ by rw [sAdeleSingleInfinite_fst_of_ne F S hw', AddChar.map_zero_eq_one])
      (fun hw ↦ (hw (Finset.mem_univ w)).elim),
    sAdeleSingleInfinite_fst_same,
    Finset.prod_eq_one (fun v _ ↦ by
      rw [sAdeleSingleInfinite_snd]; exact AddChar.map_zero_eq_one _),
    mul_one]

@[simp] theorem sStdAddChar_sAdeleSingleFinite (v : S) (x : v.1.adicCompletion F) :
    sStdAddChar F S (sAdeleSingleFinite F S v x) = localFiniteStdAddChar v.1 x := by
  classical
  rw [sStdAddChar_apply,
    Finset.prod_eq_one (fun w _ ↦ by
      rw [sAdeleSingleFinite_fst]; exact AddChar.map_zero_eq_one _),
    one_mul,
    Finset.prod_eq_single v
      (fun v' _ hv' ↦ by rw [sAdeleSingleFinite_snd_of_ne F S hv', AddChar.map_zero_eq_one])
      (fun hv ↦ (hv (Finset.mem_univ v)).elim),
    sAdeleSingleFinite_snd_same]

/-- The $S$-local standard additive character `sStdAddChar F S` is continuous on $\mathbb{A}_{F,S}$.
-/
@[continuity, fun_prop] theorem continuous_sStdAddChar : Continuous (sStdAddChar F S) :=
  (continuous_finsetProd Finset.univ fun w _ ↦
    (continuous_localInfiniteStdAddChar w).comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finsetProd Finset.univ fun v _ ↦
      (continuous_localFiniteStdAddChar v.1).comp ((continuous_apply v).comp continuous_snd))

/-- `sStdAddChar F S` is a smooth nontrivial unitary additive character of $\mathbb{A}_{F,S}$. -/
theorem isSmoothUnitaryAddChar_sStdAddChar :
    IsSmoothUnitaryAddChar (sStdAddChar F S) := by
  let w0 : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  obtain ⟨x₀, hx₀⟩ := exists_infiniteCompletion_ne_one w0
  refine ⟨continuous_sStdAddChar F S, norm_sStdAddChar F S, sAdeleSingleInfinite F S w0 x₀, ?_⟩
  rwa [sStdAddChar_sAdeleSingleInfinite]

/-- For every $S$-integer $x \in \mathcal{O}_{F,S}$, `sStdAddChar F S` takes value $1$ on its
diagonal image in $\mathbb{A}_{F,S}$. -/
@[simp] theorem sStdAddChar_sAdeleRingAlgebraMap_eq_one {x : F}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F) :
    sStdAddChar F S (sAdeleRingAlgebraMap F S x) = 1 := by
  classical
  have h1 := prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar x
  have hsub : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) x)) ⊆ (S : Set _) := by
    intro v hv
    by_contra hnot
    exact hv (localFiniteStdAddChar_eq_one_of_mem_integers v
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
        ((valued_algebraMap_adicCompletion v x).symm ▸ hx v hnot)))
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) hsub, ← Finset.prod_coe_sort S] at h1
  exact h1

/-- The $S$-local Pontryagin self-duality pairing $(x, y) \mapsto \psi_{F,S}(x y)$ on
$\mathbb{A}_{F,S}$. -/
noncomputable def sDualityPairing (x y : sAdeleRing F S) : ℂ :=
  sStdAddChar F S (x * y)

/-- Pointwise evaluation formula for `sDualityPairing F S`. -/
theorem sDualityPairing_apply (x y : sAdeleRing F S) :
    sDualityPairing F S x y = sStdAddChar F S (x * y) := rfl

/-- The canonical $S$-local Pontryagin duality homomorphism
$\mathbb{A}_{F,S} \to \widehat{\mathbb{A}_{F,S}}$ sending $x$ to $y \mapsto \psi_{F,S}(x y)$. -/
noncomputable def sDualityCharacter :
    Multiplicative (sAdeleRing F S) →* PontryaginDual (Multiplicative (sAdeleRing F S)) where
  toFun x :=
    { toFun := fun y ↦ ⟨sStdAddChar F S (x.toAdd * y.toAdd),
        mem_sphere_zero_iff_norm.mpr (norm_sStdAddChar F S _)⟩
      map_one' := Subtype.ext (by simp [AddChar.map_zero_eq_one])
      map_mul' := fun y z ↦ Subtype.ext (by
        change sStdAddChar F S (x.toAdd * (y.toAdd + z.toAdd)) = _
        rw [mul_add, AddChar.map_add_eq_mul]; rfl)
      continuous_toFun :=
        ((continuous_sStdAddChar F S).comp
          (continuous_const.mul continuous_toAdd)).subtype_mk _ }
  map_one' := PontryaginDual.ext fun y ↦ Subtype.ext
    (show sStdAddChar F S (0 * y.toAdd) = 1 by rw [zero_mul, AddChar.map_zero_eq_one])
  map_mul' x₁ x₂ := PontryaginDual.ext fun y ↦ Subtype.ext (by
    change sStdAddChar F S ((x₁.toAdd + x₂.toAdd) * y.toAdd) =
      sStdAddChar F S (x₁.toAdd * y.toAdd) * sStdAddChar F S (x₂.toAdd * y.toAdd)
    rw [add_mul, AddChar.map_add_eq_mul])

@[simp] theorem coe_sDualityCharacter_apply (x y : Multiplicative (sAdeleRing F S)) :
    (sDualityCharacter F S x y : ℂ) = sStdAddChar F S (x.toAdd * y.toAdd) := rfl

/-- The $S$-local Pontryagin duality map `sDualityCharacter F S` is continuous. -/
@[continuity, fun_prop] theorem continuous_sDualityCharacter :
    Continuous (sDualityCharacter F S) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
    ((continuous_sStdAddChar F S).comp
      ((continuous_toAdd.comp continuous_fst).mul
        (continuous_toAdd.comp continuous_snd))).subtype_mk _

/-- Stage projection from $U_S \subset \mathbb{A}_F$ onto $\mathbb{A}_{F,S}$. -/
noncomputable def adeleStageProj (x : adeleStageSubgroup F S) : sAdeleRing F S :=
  (adeleStageEquiv F S x).1

@[simp] theorem adeleStageProj_fst (x : adeleStageSubgroup F S) :
    (adeleStageProj F S x).1 = (x : 𝔸[F]).1 := rfl

@[simp] theorem adeleStageProj_snd (x : adeleStageSubgroup F S) (v : S) :
    (adeleStageProj F S x).2 v = (x : 𝔸[F]).2 v.1 := rfl

/-- Product formula for the global duality pairing on the open stage subgroup $U_S$:
$\psi_F(x y) = \psi_{F,S}(x_S y_S) \prod_{v \notin S} \psi_v(x_v y_v)$. -/
theorem globalStdAddChar_mul_eq_sStdAddChar_mul_finprod (x y : adeleStageSubgroup F S) :
    globalStdAddChar F ((x : 𝔸[F]) * y) =
      sStdAddChar F S (adeleStageProj F S x * adeleStageProj F S y) *
        ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
          localFiniteStdAddChar v.1 ((x : 𝔸[F]).2 v.1 * (y : 𝔸[F]).2 v.1) := by
  classical
  let f : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦
    localFiniteStdAddChar v (((x : 𝔸[F]) * y).2 v)
  have hfin : (Function.mulSupport f).Finite :=
    Filter.eventually_cofinite.mp <| by
      filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers ((x : 𝔸[F]) * y).2]
        with v hv
      exact localFiniteStdAddChar_eq_one_of_mem_integers v hv
  let A : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ hfin.toFinset
  have hdisj : Disjoint S (A.filter (· ∉ S)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 h1
  have hsplit : ∏ᶠ v : HeightOneSpectrum (𝓞 F), f v =
      (∏ v : S, f v.1) * ∏ᶠ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}, f v.1 := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := A)
        (fun v hv ↦ Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv)),
      finprod_eq_prod_of_mulSupport_subset
        (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ f v.1)
        (s := A.subtype (· ∉ S))
        (fun v hv ↦ Finset.mem_subtype.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv))),
      Finset.prod_subtype_eq_prod_filter, Finset.prod_coe_sort S f, ← Finset.prod_union hdisj]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, A]; tauto
  rw [globalStdAddChar_apply, show (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      localFiniteStdAddChar v (((x : 𝔸[F]) * y).2 v)) = ∏ᶠ v, f v from rfl, hsplit, ← mul_assoc]
  rfl

/-- On the open stage subgroup $U_S = \mathbb{A}_{F,S} \times \prod_{v \notin S} \mathcal{O}_{F_v}$,
the global duality pairing factors identically through `adeleStageProj F S` and `sStdAddChar F S`.
-/
theorem globalStdAddChar_mul_eq_sStdAddChar_of_mem_stageSubgroup (x y : adeleStageSubgroup F S) :
    globalStdAddChar F ((x : 𝔸[F]) * y) =
      sStdAddChar F S (adeleStageProj F S x * adeleStageProj F S y) := by
  have h1 : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      localFiniteStdAddChar v.1 ((x : 𝔸[F]).2 v.1 * (y : 𝔸[F]).2 v.1) = 1 := fun v ↦
    localFiniteStdAddChar_eq_one_of_mem_integers v.1
      ((v.1.adicCompletionIntegers F).toSubring.mul_mem (x.2 v.1 v.2) (y.2 v.1 v.2))
  rw [globalStdAddChar_mul_eq_sStdAddChar_mul_finprod, finprod_eq_one_of_forall_eq_one h1, mul_one]

private lemma eq_zero_of_forall_sStdAddChar_mul_eq_one {v : sAdeleRing F S}
    (hzero : ∀ z : sAdeleRing F S, sStdAddChar F S (z * v) = 1) : v = 0 := by
  have h1 : v.1 = 0 := funext fun w ↦ by
    by_contra hne
    have hne' : v.1 w ≠ 0 := hne
    obtain ⟨u₀, hu₀⟩ := exists_infiniteCompletion_ne_one w
    have h := hzero (sAdeleSingleInfinite F S w (u₀ * (v.1 w)⁻¹))
    have hprod : sAdeleSingleInfinite F S w (u₀ * (v.1 w)⁻¹) * v =
        sAdeleSingleInfinite F S w u₀ := by
      refine Prod.ext (funext fun w' ↦ ?_) (funext fun v' ↦ ?_)
      · change (sAdeleSingleInfinite F S w (u₀ * (v.1 w)⁻¹)).1 w' * v.1 w' =
          (sAdeleSingleInfinite F S w u₀).1 w'
        by_cases hw : w' = w
        · subst hw; simp [mul_assoc, inv_mul_cancel₀ hne']
        · simp [sAdeleSingleInfinite_fst_of_ne F S hw]
      · change (sAdeleSingleInfinite F S w (u₀ * (v.1 w)⁻¹)).2 v' * v.2 v' =
          (sAdeleSingleInfinite F S w u₀).2 v'
        simp
    rw [hprod, sStdAddChar_sAdeleSingleInfinite] at h
    exact hu₀ h
  have h2 : v.2 = 0 := funext fun v₀ ↦ by
    by_contra hne
    have hne' : v.2 v₀ ≠ 0 := hne
    obtain ⟨u₀, hu₀⟩ := exists_finiteCompletion_ne_one v₀.1
    have h := hzero (sAdeleSingleFinite F S v₀ (u₀ * (v.2 v₀)⁻¹))
    have hprod : sAdeleSingleFinite F S v₀ (u₀ * (v.2 v₀)⁻¹) * v =
        sAdeleSingleFinite F S v₀ u₀ := by
      refine Prod.ext (funext fun w' ↦ ?_) (funext fun v' ↦ ?_)
      · change (sAdeleSingleFinite F S v₀ (u₀ * (v.2 v₀)⁻¹)).1 w' * v.1 w' =
          (sAdeleSingleFinite F S v₀ u₀).1 w'
        rw [sAdeleSingleFinite_fst, sAdeleSingleFinite_fst]
        exact zero_mul (v.1 w')
      · change (sAdeleSingleFinite F S v₀ (u₀ * (v.2 v₀)⁻¹)).2 v' * v.2 v' =
          (sAdeleSingleFinite F S v₀ u₀).2 v'
        by_cases hv : v' = v₀
        · subst hv; simp [mul_assoc, inv_mul_cancel₀ hne']
        · simp [sAdeleSingleFinite_snd_of_ne F S hv]
    rw [hprod, sStdAddChar_sAdeleSingleFinite] at h
    exact hu₀ h
  exact Prod.ext h1 h2

/-- **Injectivity of the $S$-local duality pairing:** if $\psi_{F,S}(x y) = 1$ for all
$y \in \mathbb{A}_{F,S}$, then $x = 0$. -/
theorem sDualityCharacter_injective :
    Function.Injective (sDualityCharacter F S) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine Multiplicative.toAdd.injective ?_
  change x.toAdd = 0
  exact eq_zero_of_forall_sStdAddChar_mul_eq_one F S fun z ↦ by
    rw [mul_comm]
    exact congrArg (Subtype.val : Circle → ℂ) (DFunLike.congr_fun hx (Multiplicative.ofAdd z))

/-- The orthogonal subgroup $\mathcal{O}_{F,S}^\perp$ in $\mathbb{A}_{F,S}$ under the $S$-local
duality pairing `sDualityPairing F S`. -/
noncomputable def sIntegerOrtho : AddSubgroup (sAdeleRing F S) where
  carrier := {y : sAdeleRing F S |
    ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F,
      sStdAddChar F S (sAdeleRingAlgebraMap F S x * y) = 1}
  zero_mem' _ _ := by simp [AddChar.map_zero_eq_one]
  add_mem' ha hb x hx := by rw [mul_add, AddChar.map_add_eq_mul, ha x hx, hb x hx, mul_one]
  neg_mem' ha x hx := by rw [mul_neg, AddChar.map_neg_eq_inv, ha x hx, inv_one]

@[simp] theorem mem_sIntegerOrtho_iff_forall (y : sAdeleRing F S) :
    y ∈ sIntegerOrtho F S ↔
      ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F,
        sStdAddChar F S (sAdeleRingAlgebraMap F S x * y) = 1 := Iff.rfl

/-- **Exact characterization of $\mathcal{O}_{F,S}^\perp$ in $\mathbb{A}_{F,S}$:** an element lies
in $\mathcal{O}_{F,S}^\perp$ if and only if it is the diagonal image of an element $z \in F$
that lies in the inverse different ball $B_{F_v}(-v(\mathfrak{D}_{F/\mathbb{Q}}))$ at every
finite place $v \notin S$. -/
theorem mem_sIntegerOrtho_iff (y : sAdeleRing F S) :
    y ∈ sIntegerOrtho F S ↔
      ∃ z : F, sAdeleRingAlgebraMap F S z = y ∧
        ∀ v ∉ S, algebraMap F (v.adicCompletion F) z ∈ valuationBall (v.adicCompletion F)
          (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ)) := by
  classical
  refine ⟨fun hy ↦ ?_, fun ⟨z, hzy, hzball⟩ x hx ↦ ?_⟩
  · have hle : sIntegerSubgroup F S ≤ sIntegerOrtho F S := by
      intro b hb x hx
      rcases (mem_sIntegerSubgroup_iff F S b).mp hb with ⟨a, ha, rfl⟩
      rw [← map_mul, sStdAddChar_sAdeleRingAlgebraMap_eq_one F S (mul_mem hx ha)]
    have hclosed : IsClosed (sIntegerOrtho F S : Set (sAdeleRing F S)) := by
      have heq : (sIntegerOrtho F S : Set (sAdeleRing F S)) =
          ⋂ x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F,
            {y : sAdeleRing F S | sStdAddChar F S (sAdeleRingAlgebraMap F S x.1 * y) = 1} := by
        ext a; simp [mem_sIntegerOrtho_iff_forall]
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_singleton.preimage
        ((continuous_sStdAddChar F S).comp (continuous_const.mul continuous_id))
    let b := mixedEmbedding.latticeBasis F
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
    let D : Set (sAdeleRing F S) :=
      (e.symm '' parallelepiped b) ×ˢ
        Set.univ.pi (fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))
    have hD_comp : IsCompact D :=
      (b.parallelepiped.isCompact.image
        (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)).prod
        (isCompact_univ_pi fun v ↦ isCompact_adicCompletionIntegers v.1)
    have hcov : ∀ a : sAdeleRing F S, ∃ γ ∈ sIntegerSubgroup F S, a - γ ∈ D := by
      intro a
      obtain ⟨x, hx, -⟩ := existsUnique_sub_mem_sAdeleFundamentalDomain F S a
      rw [sAdeleFundamentalDomain_def] at hx
      refine ⟨sAdeleRingAlgebraMap F S x.1, (mem_sIntegerSubgroup_iff F S _).mpr ⟨x.1, x.2, rfl⟩,
        ?_, hx.2⟩
      refine ⟨e (a.1 - algebraMap F F∞ x.1), ?_, e.symm_apply_apply _⟩
      exact ZSpan.fundamentalDomain_subset_parallelepiped b (by
        have hinf : InfiniteAdeleRing.homeomorphMixedSpace F (a.1 - algebraMap F F∞ x.1) ∈
            ZSpan.fundamentalDomain b := hx.1
        simpa [e] using hinf)
    obtain ⟨m, hm, hm_mem⟩ := exists_pos_nsmul_mem_of_ortho (sIntegerSubgroup F S)
      (sIntegerOrtho F S) (sStdAddChar F S) (continuous_sStdAddChar F S)
      (norm_sStdAddChar F S) hle
      (fun u hu γ hγ ↦ by
        rcases (mem_sIntegerSubgroup_iff F S γ).mp hγ with ⟨a, ha, rfl⟩
        exact hu a ha)
      hclosed (fun _ hzero ↦ eq_zero_of_forall_sStdAddChar_mul_eq_one F S hzero) hD_comp hcov y hy
    obtain ⟨x, _, hx⟩ := (mem_sIntegerSubgroup_iff F S (m • y)).mp hm_mem
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    let z : F := x / (m : F)
    have hzy : sAdeleRingAlgebraMap F S z = y := by
      have hmul : sAdeleRingAlgebraMap F S (m : F) * y = sAdeleRingAlgebraMap F S x := by
        simpa [nsmul_eq_mul, map_natCast] using hx.symm
      calc
        sAdeleRingAlgebraMap F S z =
            sAdeleRingAlgebraMap F S (m : F)⁻¹ * sAdeleRingAlgebraMap F S x := by
          dsimp only [z]; rw [div_eq_inv_mul, map_mul]
        _ = sAdeleRingAlgebraMap F S (m : F)⁻¹ * (sAdeleRingAlgebraMap F S (m : F) * y) := by
          rw [hmul]
        _ = y := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]
    refine ⟨z, hzy, fun v₀ hv₀ ↦ ?_⟩
    refine (forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v₀
      (algebraMap F (v₀.adicCompletion F) z)).mp fun a₀ ha₀ ↦ ?_
    have hexp_bound (v : HeightOneSpectrum (𝓞 F)) :
        ∃ N : ℕ, Valued.v (algebraMap F (v.adicCompletion F) z) ≤ WithZero.exp (N : ℤ) := by
      by_cases hz0 : algebraMap F (v.adicCompletion F) z = 0
      · exact ⟨0, by simp [hz0]⟩
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hz0)
        exact ⟨k.toAdd.natAbs, by
          rw [← hk, WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe]
          exact Multiplicative.ofAdd_le.mpr (Int.le_natAbs)⟩
    choose N hN using hexp_bound
    let T_bad : Set (HeightOneSpectrum (𝓞 F)) :=
      {v | 1 < Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) z v)}
    have hT_fin : T_bad.Finite := FiniteAdeleRing.finite_valued_one_lt _
    let T : Finset (HeightOneSpectrum (𝓞 F)) := insert v₀ hT_fin.toFinset
    let xv : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F :=
      fun v ↦ if h : v = v₀ then h ▸ ⟨a₀, ha₀⟩ else 0
    obtain ⟨r, hr⟩ := HeightOneSpectrum.exists_forall_valued_sub_le T xv N
    let r' : F := algebraMap (𝓞 F) F r
    have hr'_int : r' ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F := fun v _ ↦ by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one r
    have hS1 : sStdAddChar F S (sAdeleRingAlgebraMap F S (r' * z)) = 1 := by
      rw [map_mul, hzy]; exact hy r' hr'_int
    have hglob := prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar (r' * z)
    have hS1' : (∏ w : InfinitePlace F, localInfiniteStdAddChar w
          (algebraMap F w.Completion (r' * z))) *
        ∏ v : S, localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) (r' * z)) = 1 :=
      hS1
    have h_assoc : localFiniteStdAddChar v₀ (algebraMap F (v₀.adicCompletion F) (r' * z)) = 1 := by
      have hfactor_ne (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
          v = v₀ ∨ localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) (r' * z)) = 1 := by
        by_cases hvv₀ : v = v₀
        · exact Or.inl hvv₀
        · refine Or.inr (localFiniteStdAddChar_eq_one_of_mem_integers v ?_)
          rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, Valuation.map_mul]
          by_cases hvT : v ∈ hT_fin.toFinset
          · have hrv := hr v (Finset.mem_insert_of_mem hvT)
            have hxv0 : (xv v : v.adicCompletion F) = 0 := by simp [xv, hvv₀]
            rw [hxv0, zero_sub, Valuation.map_neg] at hrv
            have hr_eq : algebraMap (𝓞 F) (v.adicCompletion F) r =
                algebraMap F (v.adicCompletion F) r' := by
              rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
            rw [← hr_eq]
            refine (mul_le_mul' hrv (hN v)).trans ?_
            rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
          · have hz_le : Valued.v (algebraMap F (v.adicCompletion F) z) ≤ 1 := by
              by_contra hgt
              have hgt' : v ∈ T_bad := by
                change 1 < Valued.v (algebraMap F (FiniteAdeleRing (𝓞 F) F) z v)
                rw [FiniteAdeleRing.algebraMap_apply]
                exact not_le.mp hgt
              exact hvT (hT_fin.mem_toFinset.mpr hgt')
            have hr_le : Valued.v (algebraMap F (v.adicCompletion F) r') ≤ 1 := by
              rw [valued_algebraMap_adicCompletion, HeightOneSpectrum.valuation_of_algebraMap]
              exact v.intValuation_le_one r
            exact mul_le_one' hr_le hz_le
      have hsupp_sub : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
          localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) (r' * z))) ⊆
          (S ∪ {v₀} : Finset (HeightOneSpectrum (𝓞 F))) := by
        intro v hv
        by_cases hvS : v ∈ S
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hvS)
        · rcases hfactor_ne v hvS with rfl | h1
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self v))
          · exact absurd h1 hv
      have hdisj : Disjoint S ({v₀} : Finset (HeightOneSpectrum (𝓞 F))) :=
        Finset.disjoint_singleton_right.mpr hv₀
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S ∪ {v₀}) hsupp_sub,
        Finset.prod_union hdisj, Finset.prod_singleton, ← Finset.prod_coe_sort S] at hglob
      have hmul1 : ((∏ w : InfinitePlace F, localInfiniteStdAddChar w
            (algebraMap F w.Completion (r' * z))) *
          ∏ v : S, localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) (r' * z))) *
          localFiniteStdAddChar v₀ (algebraMap F (v₀.adicCompletion F) (r' * z)) = 1 := by
        simpa [mul_assoc] using hglob
      rwa [hS1', one_mul] at hmul1
    have hdiff_int : (a₀ - algebraMap F (v₀.adicCompletion F) r') *
        algebraMap F (v₀.adicCompletion F) z ∈ v₀.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul]
      have hrv₀ := hr v₀ (Finset.mem_insert_self v₀ hT_fin.toFinset)
      have hxv₀ : (xv v₀ : v₀.adicCompletion F) = a₀ := by simp [xv]
      have hr_eq : algebraMap (𝓞 F) (v₀.adicCompletion F) r =
          algebraMap F (v₀.adicCompletion F) r' := by
        rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v₀.adicCompletion F)]
      rw [hxv₀] at hrv₀
      rw [← hr_eq]
      refine (mul_le_mul' hrv₀ (hN v₀)).trans ?_
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hdiff1 := localFiniteStdAddChar_eq_one_of_mem_integers v₀ hdiff_int
    have ha0_eq : a₀ * algebraMap F (v₀.adicCompletion F) z =
        (a₀ - algebraMap F (v₀.adicCompletion F) r') * algebraMap F (v₀.adicCompletion F) z +
          algebraMap F (v₀.adicCompletion F) (r' * z) := by
      rw [map_mul]; ring
    rw [ha0_eq, AddChar.map_add_eq_mul, hdiff1, h_assoc, one_mul]
  · subst hzy
    have hprod_ball (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
        algebraMap F (v.adicCompletion F) (x * z) ∈ valuationBall (v.adicCompletion F)
          (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ)) := by
      have hx0 : algebraMap F (v.adicCompletion F) x ∈ valuationBall (v.adicCompletion F) 0 := by
        rw [valuationBall_zero, SetLike.mem_coe, v.integer_eq_adicCompletionIntegers,
          ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers,
          valued_algebraMap_adicCompletion]
        exact hx v hv
      rw [map_mul]
      simpa only [zero_add] using mul_mem_valuationBall hx0 (hzball v hv)
    have hfin_one : ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteStdAddChar v (algebraMap F (v.adicCompletion F) (x * z)) =
        ∏ v : S, localFiniteStdAddChar v.1 (algebraMap F (v.1.adicCompletion F) (x * z)) := by
      refine (finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv ↦ ?_)).trans
        (Finset.prod_coe_sort S _).symm
      by_contra hvS
      exact hv (localFiniteStdAddChar_eq_one_of_mem_valuationBall v _ (hprod_ball v hvS))
    have hglob := prod_localInfiniteStdAddChar_mul_finprod_localFiniteStdAddChar (x * z)
    rw [hfin_one] at hglob
    rw [← map_mul (sAdeleRingAlgebraMap F S) x z]
    exact hglob

/-- **Exact criterion for $\mathcal{O}_{F,S}^\perp = \mathcal{O}_{F,S}$:** the orthogonal
`sIntegerOrtho F S` coincides with `sIntegerSubgroup F S` if and only if no finite place outside
$S$ divides the absolute different ideal $\mathfrak{D}_{F/\mathbb{Q}}$. -/
theorem sIntegerOrtho_eq_sIntegerSubgroup_iff :
    sIntegerOrtho F S = sIntegerSubgroup F S ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
  classical
  refine ⟨fun heq v₀ hv₀ ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hne
    have hpos : 1 ≤ multiplicity v₀.asIdeal (differentIdeal ℤ (𝓞 F)) := Nat.pos_of_ne_zero hne
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := v₀.adicCompletion F) (.ofAdd 1)
    let u : v₀.adicCompletion F := ((ϖ⁻¹ : (v₀.adicCompletion F)ˣ) : v₀.adicCompletion F)
    let a : FiniteAdeleRing (𝓞 F) F :=
      ⟨fun v ↦ if h : v = v₀ then h ▸ u else 0,
        Filter.eventually_cofinite.mpr ((Set.finite_singleton v₀).subset fun v hv ↦ by
          by_contra hne'
          have hne'' : v ≠ v₀ := hne'
          exact hv (by simp [hne'']))⟩
    have ha_v₀ : a v₀ = u := by
      change (if h : v₀ = v₀ then h ▸ u else 0) = u; simp
    have ha_ne : ∀ v, v ≠ v₀ → a v = 0 := fun v hv ↦ by
      change (if h : v = v₀ then h ▸ u else 0) = 0; simp [hv]
    obtain ⟨z, hzv₀, hzall⟩ :=
      FiniteAdeleRing.exists_forall_valued_sub_le_and_forall_valued_sub_le_one a {v₀} (fun _ ↦ 1)
    have hzv₀' : Valued.v (algebraMap F (v₀.adicCompletion F) z - u) ≤ WithZero.exp (-1 : ℤ) := by
      have h1 := hzv₀ v₀ (Finset.mem_singleton_self v₀)
      rwa [ha_v₀] at h1
    have hu_nzw : normalizedValuationWithZero (v₀.adicCompletion F) u = WithZero.exp (-1 : ℤ) := by
      rw [show u = ((ϖ⁻¹ : (v₀.adicCompletion F)ˣ) : v₀.adicCompletion F) from rfl,
        normalizedValuationWithZero_coe, map_inv, hϖ, ← ofAdd_neg, WithZero.exp_eq_coe_ofAdd]
    have hu_val : Valued.v u = WithZero.exp (1 : ℤ) := by
      have h1 := v₀.normalizedValuationWithZero_adicCompletion (K := F) u
      have h2 := congrArg Inv.inv (h1.symm.trans hu_nzw)
      rw [inv_inv, ← WithZero.exp_neg, neg_neg] at h2
      exact h2
    have hu_gt : 1 < Valued.v u := by
      rw [hu_val, ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr zero_lt_one
    have hexp_lt : WithZero.exp (-1 : ℤ) < Valued.v u := by
      rw [hu_val]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hz_eq_u : Valued.v (algebraMap F (v₀.adicCompletion F) z) = Valued.v u := by
      have htri : Valued.v (algebraMap F (v₀.adicCompletion F) z - u) < Valued.v u :=
        lt_of_le_of_lt hzv₀' hexp_lt
      have hadd := Valued.v.map_add_eq_of_lt_right htri
      rwa [sub_add_cancel] at hadd
    have hz_nint : algebraMap F (v₀.adicCompletion F) z ∉ v₀.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hz_eq_u]
      exact not_le.mpr hu_gt
    have hz_ortho : sAdeleRingAlgebraMap F S z ∈ sIntegerOrtho F S := by
      refine (mem_sIntegerOrtho_iff F S _).mpr ⟨z, rfl, fun v hv ↦ ?_⟩
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        have hz_nval : algebraMap F (v.adicCompletion F) z ∈
            valuationBall (v.adicCompletion F) (-1) := by
          rw [mem_valuationBall_iff_inv_normalizedValuationWithZero_le,
            v.normalizedValuationWithZero_adicCompletion, inv_inv, hz_eq_u, hu_val, neg_neg]
        exact hz_nval.elim (fun h ↦ h ▸ zero_mem_valuationBall _) fun h ↦
          Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
      · have hz_le1 : Valued.v (algebraMap F (v.adicCompletion F) z) ≤ 1 := by
          have h1 := hzall v
          rwa [ha_ne v hvv₀, sub_zero] at h1
        have h0 : algebraMap F (v.adicCompletion F) z ∈ valuationBall (v.adicCompletion F) 0 := by
          rwa [valuationBall_zero, SetLike.mem_coe, v.integer_eq_adicCompletionIntegers,
            ValuationSubring.mem_toSubring, HeightOneSpectrum.mem_adicCompletionIntegers]
        exact h0.elim (fun h ↦ h ▸ zero_mem_valuationBall _) fun h ↦
          Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
    rw [heq, mem_sIntegerSubgroup_iff] at hz_ortho
    obtain ⟨w, hwS, hwz⟩ := hz_ortho
    have hw_eq_z : w = z := by
      apply (algebraMap F (InfiniteAdeleRing F)).injective
      simpa using congrArg Prod.fst hwz
    subst hw_eq_z
    exact hz_nint ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v₀).mpr
      ((valued_algebraMap_adicCompletion v₀ w).symm ▸ hwS v₀ hv₀))
  · refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨z, rfl, hzball⟩ := (mem_sIntegerOrtho_iff F S y).mp hy
      refine (mem_sIntegerSubgroup_iff F S _).mpr ⟨z, fun v hv ↦ ?_, rfl⟩
      have hzb := hzball v hv
      rw [hzero v hv, Nat.cast_zero, neg_zero, valuationBall_zero, SetLike.mem_coe,
        v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
        HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion] at hzb
      exact hzb
    · rcases (mem_sIntegerSubgroup_iff F S y).mp hy with ⟨x, hx, rfl⟩
      refine (mem_sIntegerOrtho_iff F S _).mpr ⟨x, rfl, fun v hv ↦ ?_⟩
      rw [hzero v hv, Nat.cast_zero, neg_zero, valuationBall_zero, SetLike.mem_coe,
        v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
        HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion]
      exact hx v hv

/-- When $S$ contains every finite place ramified over $\mathbb{Z}$, $\mathcal{O}_{F,S}^\perp =
\mathcal{O}_{F,S}$ inside $\mathbb{A}_{F,S}$. -/
theorem sIntegerOrtho_eq_sIntegerSubgroup_of_contains_ramified
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), ¬ Algebra.IsUnramifiedAt ℤ v.asIdeal → v ∈ S) :
    sIntegerOrtho F S = sIntegerSubgroup F S := by
  refine (sIntegerOrtho_eq_sIntegerSubgroup_iff F S).mpr fun v hv ↦ ?_
  have hunram : Algebra.IsUnramifiedAt ℤ v.asIdeal := by by_contra hram; exact hv (hS v hram)
  exact multiplicity_eq_zero_of_not_dvd
    ((not_dvd_differentIdeal_iff (A := ℤ) (B := 𝓞 F) (P := v.asIdeal)).mpr hunram)

/-- Over $\mathbb{Q}$, $\mathcal{O}_{\mathbb{Q},S}^\perp = \mathcal{O}_{\mathbb{Q},S}$ for every
finite set $S$ of finite places. -/
theorem sIntegerOrtho_rat_eq_sIntegerSubgroup (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    sIntegerOrtho ℚ S = sIntegerSubgroup ℚ S := by
  classical
  refine (sIntegerOrtho_eq_sIntegerSubgroup_iff ℚ S).mpr fun v _ ↦ ?_
  have hfin : (Function.mulSupport (localDifferentNorm (F := ℚ))).Finite :=
    Filter.eventually_cofinite.mp (eventually_localDifferentNorm_eq_one ℚ)
  have hprod : ∏ w ∈ hfin.toFinset, localDifferentNorm w = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ fun _ hw ↦ hfin.mem_toFinset.mpr hw,
      finprod_localDifferentNorm_eq_natAbs_discr ℚ, NumberField.discr_rat]
    rfl
  by_cases hv : v ∈ hfin.toFinset
  · exact (localDifferentNorm_eq_one_iff v).mp ((Finset.prod_eq_one_iff.mp hprod) v hv)
  · rw [hfin.mem_toFinset, Function.mem_mulSupport, not_not] at hv
    exact (localDifferentNorm_eq_one_iff v).mp hv

/-- For any number field with $\lvert D_F \rvert > 1$, the orthogonal of $\mathcal{O}_F$ in
$F_\infty = \mathbb{A}_{F,\emptyset}$ is strictly larger than $\mathcal{O}_F$. -/
theorem sIntegerOrtho_ne_sIntegerSubgroup_empty_of_one_lt_natAbs_discr
    (hD : 1 < (NumberField.discr F).natAbs) :
    sIntegerOrtho F ∅ ≠ sIntegerSubgroup F ∅ := by
  intro heq
  have hall := (sIntegerOrtho_eq_sIntegerSubgroup_iff F ∅).mp heq
  have h1 : ∏ᶠ v : HeightOneSpectrum (𝓞 F), localDifferentNorm v = 1 :=
    finprod_eq_one_of_forall_eq_one fun v ↦
      (localDifferentNorm_eq_one_iff v).mpr (hall v (Finset.notMem_empty v))
  rw [finprod_localDifferentNorm_eq_natAbs_discr F] at h1
  omega

/-- Concrete non-vacuous positive instance: over $\mathbb{Q}$ with $S = \emptyset$,
$\mathbb{Z}^\perp = \mathbb{Z}$ in $\mathbb{R} = \mathbb{Q}_\infty$. -/
theorem sIntegerOrtho_rat_empty_eq :
    sIntegerOrtho ℚ ∅ = sIntegerSubgroup ℚ ∅ :=
  sIntegerOrtho_rat_eq_sIntegerSubgroup ∅

/-- Concrete non-vacuous ramified sharpness instance: for $\mathbb{Q}(i)$ with $S = \emptyset$,
the prime $2$ divides the discriminant $-4$, so $\mathbb{Z}[i]^\perp \neq \mathbb{Z}[i]$ in
$\mathbb{C} = \mathbb{Q}(i)_\infty$. -/
theorem sIntegerOrtho_gaussianRationals_empty_ne :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
    sIntegerOrtho (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) ∅ ≠
      sIntegerSubgroup (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) ∅ := by
  let _ : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  refine sIntegerOrtho_ne_sIntegerSubgroup_empty_of_one_lt_natAbs_discr _ ?_
  rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (d := -1)
    isUnit_one.neg.squarefree (by decide)]
  norm_num

end SLocalDuality

end GlobalAndSLocalCharacters

end

end NumberField.AdelicTamagawa
