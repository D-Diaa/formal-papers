module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineWeyl

/-!
# Extended Demazure Multiplicativity and Bruhat–Dominance Equivalence

Establishes the key extended affine Weyl group combinatorics used in the mod-`p` spherical
Satake isomorphism:

1. **Dominant orbit uniqueness and double-coset bijection**: proves
   `eq_of_weylActCoweight_dominant`, `exists_weylActCoweight_dominant`, and
   `existsUnique_antiDominant_doubleCoset` (`W_0 \ W_D / W_0 ≃ X_*(T)_-`).
2. **Maximality and extended Demazure multiplicativity**: proves that `w₀ * t_μ` is the unique
   longest element of `W_0 * t_μ * W_0` (`extLength_le_longest_mul_transAff_of_dominant`),
   `(w₀ * t_μ) ⋆ (w₀ * t_ν) = w₀ * t_{μ + ν}` (`extDemazureMul_longest_transAff_of_dominant`),
   and two-sided `W_0`-invariance of `{x | x ≤ w₀ * t_μ}` (`extBruhatLE_finWeylAff_mul_iff`).
3. **Bruhat–dominance equivalence**: proves that for anti-dominant `μ`,
   `x ≤ w₀ * t_{-μ}` holds in `ExtBruhatLE` iff `x ∈ W_0 * t_{-lam} * W_0` for some anti-dominant
   `lam` with `lam - μ ∈ Q_+^∨` (`extBruhatLE_longest_transAff_iff_antiDominant`).
-/

public section

open TauCeti
open RootPairing.AffineCoxeter
open AlgebraicGeometry.Parahoric

namespace TauCeti.DynkinType.ChevalleyDatum

section AffineDominance

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Part 1: Dominant Orbit Uniqueness and Double-Coset Bijection -/

private theorem weylActCoweight_longestElement_antiDominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) :
    ∀ i : Fin t.rank,
      D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ
        D.weylActCoweight (TauCeti.longestElement (t.rationalRootSystem ht)
          (t.rationalBase ht)) μ ≤ 0 := by
  let P := t.rationalRootSystem ht
  intro i
  rw [D.coordinateRoot_dotProduct_weylActCoweight, TauCeti.longestElement_inv]
  obtain ⟨j, hj⟩ := exists_longestElement_simpleIndex_eq_neg (ht := ht) i
  rw [hj]
  have hq : ((D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ
      μ : ℤ) : ℚ) = -((D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ μ : ℤ) : ℚ) := by
    rw [← D.root'_coweightEmbed, ← D.root'_coweightEmbed, RootPairing.root'_reflectionPerm_self,
      LinearMap.neg_apply]
  have hz : D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ μ =
      -(D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ μ) := by exact_mod_cast hq
  rw [hz]
  linarith [hμ j]

private theorem coroot_nonneg_of_isPos {γ : Fin t.numRoots}
    (hγ : (t.rationalBase ht).IsPos γ) (i : Fin t.rank) :
    0 ≤ (t.rationalRootSystem ht).coroot γ i := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hflip : b.flip.IsPos γ := (RootPairing.Base.isPos_flip_iff P b γ).mpr hγ
  obtain ⟨f, _, hsum⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P.flip b.flip
    ((TauCeti.mem_posRoots P.flip b.flip γ).mpr hflip)
  have heq : P.coroot γ i = (∑ j ∈ b.flip.support, f j • P.coroot j) i := congrFun hsum i
  rw [heq, Finset.sum_apply]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj' : j ∈ b.support := by simpa using hj
  obtain ⟨k, rfl⟩ := t.exists_simpleIndex_eq_of_mem_support (ht := ht) hj'
  rw [Pi.smul_apply, nsmul_eq_mul, coroot_rationalRootSystem_simpleIndex (ht := ht)]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- If `v : Fin t.rank → ℚ` is dominant, every `W_0`-conjugate `w v` lies coordinatewise below `v`
in the simple-coroot basis. -/
theorem ratWeylCoweightHom_apply_le_of_dominant {v : Fin t.rank → ℚ}
    (hv : ∀ i : Fin t.rank, 0 ≤ (t.rationalRootSystem ht).root' (t.simpleIndex ht i) v)
    (w : (t.rationalRootSystem ht).weylGroup) (k : Fin t.rank) :
    ratWeylCoweightHom (ht := ht) w v k ≤ v k := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  suffices h : ∀ n : ℕ, ∀ u : P.weylGroup, (TauCeti.inversions P b u).ncard ≤ n →
      ratWeylCoweightHom (ht := ht) u v k ≤ v k from
    h (TauCeti.inversions P b w).ncard w le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hemp : TauCeti.inversions P b u = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hu)
    rw [TauCeti.eq_one_of_inversions_eq_empty hemp]
    simp
  | succ n ih =>
    intro u hu
    rcases eq_or_ne u 1 with rfl | hne
    · simp
    · obtain ⟨α, hαsupp, hαinv⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne
      obtain ⟨j, rfl⟩ := t.exists_simpleIndex_eq_of_mem_support (ht := ht) hαsupp
      set s := RootPairing.weylGroup.ofIdx P (t.simpleIndex ht j)
      have hcard : (TauCeti.inversions P b (u * s)).ncard + 1 =
          (TauCeti.inversions P b u).ncard :=
        TauCeti.ncard_inversions_mul_ofIdx_of_mem P u b hαsupp hαinv
      have hih := ih (u * s) (by omega)
      have hstep : ratWeylCoweightHom (ht := ht) u v =
          ratWeylCoweightHom (ht := ht) (u * s) v -
            P.root' (t.simpleIndex ht j) v •
              P.coroot (P.weylGroupToPerm (u * s) (t.simpleIndex ht j)) := by
        have hus : u = (u * s) * s := by
          rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
        conv_lhs => rw [hus]
        rw [map_mul, mul_apply_eq_comp, ratWeylCoweightHom_ofIdx, P.coreflection_apply,
          map_sub, map_smul, ratWeylCoweightHom_coroot]
      have hβpos : b.IsPos (P.weylGroupToPerm (u * s) (t.simpleIndex ht j)) := by
        have hneg := ((TauCeti.mem_inversions P b u _).mp hαinv).2
        rw [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
        have hperm : P.weylGroupToPerm u (P.reflectionPerm (t.simpleIndex ht j)
            (t.simpleIndex ht j)) =
            P.reflectionPerm (P.weylGroupToPerm u (t.simpleIndex ht j))
              (P.weylGroupToPerm u (t.simpleIndex ht j)) := by
          apply P.root.injective
          rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self, smul_neg,
            P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self]
        rw [hperm, b.isPos_iff]
        rw [b.isPos_iff] at hneg
        have hh : b.height (P.reflectionPerm (P.weylGroupToPerm u (t.simpleIndex ht j))
            (P.weylGroupToPerm u (t.simpleIndex ht j))) =
            -b.height (P.weylGroupToPerm u (t.simpleIndex ht j)) := by
          rw [b.height_reflectionPerm, P.pairingIn_same]; ring
        have hne0 := b.height_ne_zero (P.weylGroupToPerm u (t.simpleIndex ht j))
        omega
      have hterm := mul_nonneg (hv j) (coroot_nonneg_of_isPos (ht := ht) hβpos k)
      have heval := congrFun hstep k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heval
      linarith

/-- Two dominant coweights in the same `W_0`-orbit are equal. -/
theorem eq_of_weylActCoweight_dominant {μ ν : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (hν : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν)
    {w : (t.rationalRootSystem ht).weylGroup} (hw : D.weylActCoweight w μ = ν) : μ = ν := by
  have hμq : ∀ i, 0 ≤ (t.rationalRootSystem ht).root' (t.simpleIndex ht i) (D.coweightEmbed μ) :=
    fun i => by rw [D.root'_coweightEmbed]; exact_mod_cast hμ i
  have hνq : ∀ i, 0 ≤ (t.rationalRootSystem ht).root' (t.simpleIndex ht i) (D.coweightEmbed ν) :=
    fun i => by rw [D.root'_coweightEmbed]; exact_mod_cast hν i
  apply D.coweightEmbed_injective
  ext k
  have h1 := ratWeylCoweightHom_apply_le_of_dominant (ht := ht) hμq w k
  rw [← D.coweightEmbed_weylActCoweight, hw] at h1
  have h2 := ratWeylCoweightHom_apply_le_of_dominant (ht := ht) hνq w⁻¹ k
  have hinv : D.weylActCoweight w⁻¹ ν = μ := by
    rw [← hw, ← D.weylActCoweight_mul, inv_mul_cancel, D.weylActCoweight_one]
  rw [← D.coweightEmbed_weylActCoweight, hinv] at h2
  linarith

/-- Every integral coweight is `W_0`-conjugate to a dominant coweight. -/
theorem exists_weylActCoweight_dominant (μ : Fin t.rank → ℤ) :
    ∃ w : (t.rationalRootSystem ht).weylGroup,
      ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.weylActCoweight w μ := by
  let P := t.rationalRootSystem ht
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  obtain ⟨w, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset P.weylGroup)
    (fun u => twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed (D.weylActCoweight u μ))
    Finset.univ_nonempty
  refine ⟨w, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  let s := RootPairing.weylGroup.ofIdx P (t.simpleIndex ht i)
  have hle := hmax (s * w) (Finset.mem_univ _)
  have hstep : D.coweightEmbed (D.weylActCoweight (s * w) μ) =
      D.coweightEmbed (D.weylActCoweight w μ) -
        ((D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.weylActCoweight w μ : ℤ) : ℚ) •
          P.coroot (t.simpleIndex ht i) := by
    rw [D.weylActCoweight_mul, D.coweightEmbed_weylActCoweight, ratWeylCoweightHom_ofIdx,
      P.coreflection_apply, D.root'_coweightEmbed]
  rw [hstep, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    twoRhoRat_dotProduct_simpleCoroot (ht := ht)] at hle
  have hltq : ((D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.weylActCoweight w μ : ℤ) : ℚ) < 0 := by
    exact_mod_cast hlt
  linarith

/-- Every `W_0`-double coset in `D.extAffineWeylSubgroup` contains a unique anti-dominant
translation `t_{-μ}`. -/
theorem existsUnique_antiDominant_doubleCoset (x : D.extAffineWeylSubgroup) :
    ∃! μ : {ν : Fin t.rank → ℤ // ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν ≤ 0},
      ∃ w₁ w₂ : (t.rationalRootSystem ht).weylGroup,
        x = D.finWeylAff w₁ * D.transAff (-μ.1) * D.finWeylAff w₂ := by
  obtain ⟨⟨ν, w⟩, hx, -⟩ := D.existsUnique_transAff_mul_finWeylAff x
  obtain ⟨u, hu⟩ := D.exists_weylActCoweight_dominant ν
  let μ0 : Fin t.rank → ℤ := -(D.weylActCoweight u ν)
  have hμ0 : ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ0 ≤ 0 := fun i => by
    simp only [μ0, dotProduct_neg]; linarith [hu i]
  refine ⟨⟨μ0, hμ0⟩, ⟨u⁻¹, u * w, ?_⟩, ?_⟩
  · rw [show -μ0 = D.weylActCoweight u ν from neg_neg _,
      D.finWeylAff_mul_transAff, ← D.weylActCoweight_mul, inv_mul_cancel, D.weylActCoweight_one,
      mul_assoc, ← map_mul, inv_mul_cancel_left]
    exact hx
  · rintro ⟨μ', hμ'⟩ ⟨w₁, w₂, hx'⟩
    have hx'' : D.transAff ν * D.finWeylAff w =
        D.transAff (D.weylActCoweight w₁ (-μ')) * D.finWeylAff (w₁ * w₂) := by
      rw [← hx, hx', D.finWeylAff_mul_transAff, mul_assoc, ← map_mul]
    have hνeq : ν = D.weylActCoweight w₁ (-μ') := by
      have h0 := congrArg (fun g : D.extAffineWeylSubgroup => g.1 0) hx''
      simp only [Subgroup.coe_mul, coe_transAff, coe_finWeylAff, AffineEquiv.coe_mul,
        Function.comp_apply, LinearEquiv.coe_toAffineEquiv, map_zero, AffineEquiv.constVAdd_apply,
        vadd_eq_add, add_zero] at h0
      exact D.coweightEmbed_injective h0
    have hdom' : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-μ') := fun i => by
      rw [dotProduct_neg]; linarith [hμ' i]
    have heq : -μ' = D.weylActCoweight u ν := D.eq_of_weylActCoweight_dominant hdom' hu
      (w := u * w₁) (by rw [D.weylActCoweight_mul, ← hνeq])
    apply Subtype.ext
    simpa [μ0] using congrArg Neg.neg heq

/-! ### Part 2: Maximality of `w₀ * t_μ` and Extended Demazure Multiplicativity -/

/-- **`w₀ * t_μ` is the unique longest element of `W_0 * t_μ * W_0`** for dominant `μ`. -/
theorem extLength_le_longest_mul_transAff_of_dominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (w₁ w₂ : (t.rationalRootSystem ht).weylGroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.extLength (D.finWeylAff w₁ * D.transAff μ * D.finWeylAff w₂) ≤
      D.extLength (D.finWeylAff w₀ * D.transAff μ) ∧
    (D.extLength (D.finWeylAff w₁ * D.transAff μ * D.finWeylAff w₂) =
      D.extLength (D.finWeylAff w₀ * D.transAff μ) →
        D.finWeylAff w₁ * D.transAff μ * D.finWeylAff w₂ =
          D.finWeylAff w₀ * D.transAff μ) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  set ν := D.weylActCoweight w₁ μ
  set w := w₁ * w₂
  have hrewrite : D.finWeylAff w₁ * D.transAff μ * D.finWeylAff w₂ =
      D.transAff ν * D.finWeylAff w := by
    rw [D.finWeylAff_mul_transAff, mul_assoc, ← map_mul]
  have hsum_abs : ∑ γ ∈ posRootFinset (ht := ht), (D.coordinateRoot γ ⬝ᵥ ν).natAbs =
      D.extLength (D.transAff μ) := by
    rw [D.extLength_transAff_of_dominant hμ]
    let f : Fin t.numRoots → Fin t.numRoots := fun γ =>
      let r := P.weylGroupToPerm w₁⁻¹ γ
      if 0 < b.height r then r else P.reflectionPerm r r
    have hneg_pos : ∀ r : Fin t.numRoots,
        ¬ 0 < b.height r → 0 < b.height (P.reflectionPerm r r) := by
      intro r hr
      have hh : b.height (P.reflectionPerm r r) = -b.height r := by
        rw [b.height_reflectionPerm, P.pairingIn_same]; ring
      have hne := b.height_ne_zero r
      omega
    have hf_maps : ∀ γ ∈ posRootFinset (ht := ht), f γ ∈ posRootFinset (ht := ht) := by
      intro γ _
      rw [mem_posRootFinset_iff, b.isPos_iff]
      dsimp only [f]
      split_ifs with h
      · exact h
      · exact hneg_pos _ h
    have hf_inj : ∀ γ₁ ∈ posRootFinset (ht := ht), ∀ γ₂ ∈ posRootFinset (ht := ht),
        f γ₁ = f γ₂ → γ₁ = γ₂ := by
      intro γ₁ h₁ γ₂ h₂ hfeq
      have h1pos := b.isPos_iff.mp ((mem_posRootFinset_iff (ht := ht) γ₁).mp h₁)
      have h2pos := b.isPos_iff.mp ((mem_posRootFinset_iff (ht := ht) γ₂).mp h₂)
      dsimp only [f] at hfeq
      have hne_neg : ∀ a b' : Fin t.numRoots, 0 < b.height a → 0 < b.height b' →
          a ≠ P.reflectionPerm b' b' := by
        intro a b' ha hb heq
        have hh : b.height (P.reflectionPerm b' b') = -b.height b' := by
          rw [b.height_reflectionPerm, P.pairingIn_same]; ring
        have h1 := congrArg b.height heq
        omega
      split_ifs at hfeq with c1 c2 c2
      · exact (P.weylGroupToPerm w₁⁻¹).injective hfeq
      · exfalso
        have hperm := congrArg (P.weylGroupToPerm w₁) hfeq
        have hpm : P.weylGroupToPerm w₁ (P.reflectionPerm (P.weylGroupToPerm w₁⁻¹ γ₂)
            (P.weylGroupToPerm w₁⁻¹ γ₂)) = P.reflectionPerm γ₂ γ₂ := by
          apply P.root.injective
          rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self, smul_neg,
            P.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply, P.root_reflectionPerm, P.reflection_apply_self]
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
          hpm] at hperm
        exact hne_neg γ₁ γ₂ h1pos h2pos hperm
      · exfalso
        have hperm := congrArg (P.weylGroupToPerm w₁) hfeq.symm
        have hpm : P.weylGroupToPerm w₁ (P.reflectionPerm (P.weylGroupToPerm w₁⁻¹ γ₁)
            (P.weylGroupToPerm w₁⁻¹ γ₁)) = P.reflectionPerm γ₁ γ₁ := by
          apply P.root.injective
          rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self, smul_neg,
            P.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply, P.root_reflectionPerm, P.reflection_apply_self]
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
          hpm] at hperm
        exact hne_neg γ₂ γ₁ h2pos h1pos hperm
      · have h2 := congrArg (fun r => P.reflectionPerm r r) hfeq
        simp only [RootPairing.reflectionPerm_reflectionPerm_self] at h2
        exact (P.weylGroupToPerm w₁⁻¹).injective h2
    have hf_surj : ∀ β ∈ posRootFinset (ht := ht), ∃ γ, ∃ (_ : γ ∈ posRootFinset (ht := ht)),
        f γ = β := by
      intro β hβ
      have hβpos := b.isPos_iff.mp ((mem_posRootFinset_iff (ht := ht) β).mp hβ)
      by_cases hpos : 0 < b.height (P.weylGroupToPerm w₁ β)
      · refine ⟨P.weylGroupToPerm w₁ β, (mem_posRootFinset_iff (ht := ht) _).mpr
          (b.isPos_iff.mpr hpos), ?_⟩
        dsimp only [f]
        have hcancel : P.weylGroupToPerm w₁⁻¹ (P.weylGroupToPerm w₁ β) = β := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        rw [hcancel]
        simp [hβpos]
      · refine ⟨P.reflectionPerm (P.weylGroupToPerm w₁ β) (P.weylGroupToPerm w₁ β),
          (mem_posRootFinset_iff (ht := ht) _).mpr (b.isPos_iff.mpr (hneg_pos _ hpos)), ?_⟩
        have hpm : P.weylGroupToPerm w₁⁻¹ (P.reflectionPerm (P.weylGroupToPerm w₁ β)
            (P.weylGroupToPerm w₁ β)) = P.reflectionPerm β β := by
          apply P.root.injective
          rw [← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self, smul_neg,
            P.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply, P.root_reflectionPerm, P.reflection_apply_self]
        have hnegβ : ¬ 0 < b.height (P.reflectionPerm β β) := by
          have hh : b.height (P.reflectionPerm β β) = -b.height β := by
            rw [b.height_reflectionPerm, P.pairingIn_same]; ring
          omega
        dsimp only [f]
        rw [hpm]
        simp [hnegβ]
    refine Finset.sum_bij (fun γ _ => f γ) hf_maps hf_inj hf_surj fun γ _ => ?_
    have hdot : D.coordinateRoot γ ⬝ᵥ ν = D.coordinateRoot (P.weylGroupToPerm w₁⁻¹ γ) ⬝ᵥ μ :=
      D.coordinateRoot_dotProduct_weylActCoweight w₁ γ μ
    rw [hdot]
    dsimp only [f]
    split_ifs with hpos
    · have hnn := D.coordinateRoot_dotProduct_nonneg_of_dominant hμ (b.isPos_iff.mpr hpos)
      omega
    · have hnp : D.coordinateRoot (P.reflectionPerm (P.weylGroupToPerm w₁⁻¹ γ)
          (P.weylGroupToPerm w₁⁻¹ γ)) ⬝ᵥ μ =
          -(D.coordinateRoot (P.weylGroupToPerm w₁⁻¹ γ) ⬝ᵥ μ) := by
        have hq : ((D.coordinateRoot (P.reflectionPerm (P.weylGroupToPerm w₁⁻¹ γ)
            (P.weylGroupToPerm w₁⁻¹ γ)) ⬝ᵥ μ : ℤ) : ℚ) =
            -((D.coordinateRoot (P.weylGroupToPerm w₁⁻¹ γ) ⬝ᵥ μ : ℤ) : ℚ) := by
          rw [← D.root'_coweightEmbed, ← D.root'_coweightEmbed,
            RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply]
        exact_mod_cast hq
      have hnn := D.coordinateRoot_dotProduct_nonneg_of_dominant hμ
        (b.isPos_iff.mpr (hneg_pos _ hpos))
      rw [hnp] at hnn ⊢
      omega
  have hterm_le : ∀ γ ∈ posRootFinset (ht := ht),
      (if 0 < b.height (P.weylGroupToPerm w⁻¹ γ) then
        (D.coordinateRoot γ ⬝ᵥ ν).natAbs else (D.coordinateRoot γ ⬝ᵥ ν - 1).natAbs) ≤
      (D.coordinateRoot γ ⬝ᵥ ν).natAbs + 1 := fun γ _ => by
    split_ifs <;> omega
  have hrhs_eq : D.extLength (D.finWeylAff w₀ * D.transAff μ) =
      ∑ γ ∈ posRootFinset (ht := ht), ((D.coordinateRoot γ ⬝ᵥ ν).natAbs + 1) := by
    rw [D.extLength_finWeylAff_mul_transAff_of_dominant hμ, D.extLength_finWeylAff_longestElement,
      Finset.sum_add_distrib, hsum_abs, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
  refine ⟨?_, ?_⟩
  · rw [hrewrite, D.extLength_transAff_mul_finWeylAff, hrhs_eq]
    exact Finset.sum_le_sum hterm_le
  · intro heq
    rw [hrewrite, D.extLength_transAff_mul_finWeylAff, hrhs_eq] at heq
    have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq
    have hwinv : w⁻¹ = w₀ := by
      apply TauCeti.eq_longestElement_of_inversions_eq_posRoots
      ext γ
      rw [TauCeti.mem_inversions, TauCeti.mem_posRoots]
      constructor
      · exact fun h => h.1
      · intro hγpos
        refine ⟨hγpos, ?_⟩
        have hγeq := hall γ ((mem_posRootFinset_iff (ht := ht) γ).mpr hγpos)
        by_contra hpos
        have hht : 0 < b.height (P.weylGroupToPerm w⁻¹ γ) := b.isPos_iff.mp hpos
        simp only [hht, ↓reduceIte] at hγeq
        omega
    have hw_eq : w = w₀ := by
      have := congrArg Inv.inv hwinv
      rwa [inv_inv, TauCeti.longestElement_inv] at this
    have hν_anti : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν ≤ 0 := by
      intro i
      have hi_pos : b.IsPos (t.simpleIndex ht i) :=
        b.isPos_of_mem_support (t.simpleIndex_mem_support (ht := ht) i)
      have hγeq := hall (t.simpleIndex ht i) ((mem_posRootFinset_iff (ht := ht) _).mpr hi_pos)
      have hnot : ¬ 0 < b.height (P.weylGroupToPerm w⁻¹ (t.simpleIndex ht i)) := by
        rw [← b.isPos_iff, hwinv]
        exact (TauCeti.mem_negRoots P b _).mp (TauCeti.mapsTo_posRoots_negRoots_longestElement P b
          ((TauCeti.mem_posRoots P b _).mpr hi_pos))
      simp only [hnot, ↓reduceIte] at hγeq
      omega
    have hdom_negν : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-ν) := fun i => by
      rw [dotProduct_neg]; linarith [hν_anti i]
    have hdom_negw₀μ : ∀ i,
        0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-D.weylActCoweight w₀ μ) := fun i => by
      rw [dotProduct_neg]
      linarith [D.weylActCoweight_longestElement_antiDominant hμ i]
    have hν_eq : ν = D.weylActCoweight w₀ μ := by
      have hneg := D.eq_of_weylActCoweight_dominant hdom_negν hdom_negw₀μ
        (w := w₀ * w₁⁻¹) (by
          rw [map_neg, show ν = D.weylActCoweight w₁ μ from rfl, ← D.weylActCoweight_mul,
            mul_assoc, inv_mul_cancel, mul_one])
      exact neg_inj.mp hneg
    rw [hrewrite, hν_eq, hw_eq, ← D.finWeylAff_mul_transAff]

private theorem extDemazureMul_simple_longest (i : (t.rationalBase ht).support) :
    let P := t.rationalRootSystem ht
    let w₀ := TauCeti.longestElement P (t.rationalBase ht)
    D.extDemazureMul (D.finWeylAff (RootPairing.weylGroup.ofIdx P i.1)) (D.finWeylAff w₀) =
      D.finWeylAff w₀ := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  apply D.extAffineWeylEquiv.injective
  rw [extAffineWeylEquiv_extDemazureMul]
  have hsi_eq : D.finWeylAff (RootPairing.weylGroup.ofIdx P i.1) =
      ⟨(affineSimpleRefl P b (some i)).1,
        D.affineWeylGroup_le_extAffineWeylSubgroup (affineSimpleRefl P b (some i)).2⟩ := by
    apply Subtype.ext
    rw [coe_finWeylAff, coe_affineSimpleRefl, b.affineWallReflection_some,
      ratWeylCoweightHom_ofIdx (ht := ht) i.1]
  have hsi_inl : D.extAffineWeylEquiv (D.finWeylAff (RootPairing.weylGroup.ofIdx P i.1)) =
      SemidirectProduct.inl ((affineCoxeterSystemD t ht).simple (some i)) := by
    rw [hsi_eq, D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup, affineCoxeterSystem_simple]
  have hw₀_inl : D.extAffineWeylEquiv (D.finWeylAff w₀) =
      SemidirectProduct.inl ⟨(D.finWeylAff w₀).1, D.finWeylAff_mem_affineWeylGroup w₀⟩ := by
    have hsub : D.finWeylAff w₀ =
        ⟨(D.finWeylAff w₀).1,
          D.affineWeylGroup_le_extAffineWeylSubgroup (D.finWeylAff_mem_affineWeylGroup w₀)⟩ :=
      Subtype.ext rfl
    conv_lhs => rw [hsub]
    exact D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup
      ⟨(D.finWeylAff w₀).1, D.finWeylAff_mem_affineWeylGroup w₀⟩
  rw [hsi_inl, hw₀_inl, extendedDemazureMul_inl, CoxeterSystem.simple_demazureMul,
    CoxeterSystem.demazureLeftStep_of_isLeftDescent]
  rw [CoxeterSystem.IsLeftDescent, affineCoxeterSystem_simple,
    length_affineCoxeterSystem, length_affineCoxeterSystem]
  have h1 : alcoveLength P b ((affineSimpleRefl P b (some i)) *
      ⟨(D.finWeylAff w₀).1, D.finWeylAff_mem_affineWeylGroup w₀⟩).1 =
      D.extLength (D.finWeylAff (RootPairing.weylGroup.ofIdx P i.1 * w₀)) := by
    rw [D.extLength_eq_alcoveLength, map_mul]
    congr 1
    exact congrArg (fun g : D.extAffineWeylSubgroup => (g * D.finWeylAff w₀).1) hsi_eq.symm
  have h2' : alcoveLength P b (D.finWeylAff w₀).1 = D.extLength (D.finWeylAff w₀) :=
    (D.extLength_eq_alcoveLength _).symm
  rw [h1, h2', D.extLength_finWeylAff, D.extLength_finWeylAff]
  have hlt := TauCeti.ncard_inversions_longestElement_mul_add_ncard_inversions P b
    (RootPairing.weylGroup.ofIdx P i.1)
  have hinv_eq : (TauCeti.inversions P b (RootPairing.weylGroup.ofIdx P i.1 * w₀)).ncard =
      (TauCeti.inversions P b (w₀ * RootPairing.weylGroup.ofIdx P i.1)).ncard := by
    rw [← TauCeti.ncard_inversions_inv, mul_inv_rev, TauCeti.longestElement_inv,
      RootPairing.weylGroup.ofIdx_inv_eq]
  rw [hinv_eq, TauCeti.ncard_inversions_ofIdx P b i.2] at *
  change (TauCeti.inversions P b (w₀ * RootPairing.weylGroup.ofIdx P i.1)).ncard <
    (TauCeti.inversions P b w₀).ncard
  rw [TauCeti.ncard_inversions_longestElement]
  omega

private theorem extDemazureMul_finWeylAff_longest (w : (t.rationalRootSystem ht).weylGroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.extDemazureMul (D.finWeylAff w) (D.finWeylAff w₀) = D.finWeylAff w₀ := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  suffices h : ∀ n : ℕ, ∀ u : P.weylGroup, (TauCeti.inversions P b u).ncard = n →
      D.extDemazureMul (D.finWeylAff u) (D.finWeylAff w₀) = D.finWeylAff w₀ from
    h (TauCeti.inversions P b w).ncard w rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hemp : TauCeti.inversions P b u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hu
    rw [TauCeti.eq_one_of_inversions_eq_empty hemp, map_one]
    apply D.extAffineWeylEquiv.injective
    simp
  | succ n ih =>
    intro u hu
    have hne : u⁻¹ ≠ 1 := by
      intro hinv
      have hu1 : u = 1 := inv_eq_one.mp hinv
      rw [hu1, TauCeti.inversions_one, Set.ncard_empty] at hu
      exact Nat.zero_ne_add_one n hu
    obtain ⟨α, hαsupp, hαinv⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne
    set s := RootPairing.weylGroup.ofIdx P α
    set v := s * u
    have hcard : (TauCeti.inversions P b v).ncard = n := by
      have h1 : (TauCeti.inversions P b (u⁻¹ * s)).ncard + 1 =
          (TauCeti.inversions P b u⁻¹).ncard :=
        TauCeti.ncard_inversions_mul_ofIdx_of_mem P u⁻¹ b hαsupp hαinv
      have h2 : (TauCeti.inversions P b v).ncard = (TauCeti.inversions P b (u⁻¹ * s)).ncard := by
        rw [← TauCeti.ncard_inversions_inv P b v, mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq]
      have h3 : (TauCeti.inversions P b u⁻¹).ncard = (TauCeti.inversions P b u).ncard :=
        TauCeti.ncard_inversions_inv P b u
      omega
    have hu_eq : u = s * v := by
      simp only [v, s, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]
    have hlen : D.extLength (D.finWeylAff s * D.finWeylAff v) =
        D.extLength (D.finWeylAff s) + D.extLength (D.finWeylAff v) := by
      rw [← map_mul, ← hu_eq, D.extLength_finWeylAff, D.extLength_finWeylAff,
        D.extLength_finWeylAff, TauCeti.ncard_inversions_ofIdx P b hαsupp, hu, hcard]
      omega
    have hdem : D.finWeylAff u = D.extDemazureMul (D.finWeylAff s) (D.finWeylAff v) := by
      rw [D.extDemazureMul_eq_mul_of_extLength_add hlen, ← map_mul, ← hu_eq]
    rw [hdem, D.extDemazureMul_assoc, ih v hcard]
    exact D.extDemazureMul_simple_longest ⟨α, hαsupp⟩

private theorem extDemazureMul_longest_finWeylAff (w : (t.rationalRootSystem ht).weylGroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.extDemazureMul (D.finWeylAff w₀) (D.finWeylAff w) = D.finWeylAff w₀ := by
  let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
  apply D.extAffineWeylEquiv.injective
  apply inv_injective
  rw [extAffineWeylEquiv_extDemazureMul, inv_extendedDemazureMul, ← map_inv, ← map_inv,
    ← map_inv, ← map_inv, TauCeti.longestElement_inv, ← extAffineWeylEquiv_extDemazureMul,
    D.extDemazureMul_finWeylAff_longest w⁻¹]

/-- **Extended Demazure multiplicativity for dominant translations**:
`(w₀ * t_μ) ⋆ (w₀ * t_ν) = w₀ * t_{μ + ν}`. -/
theorem extDemazureMul_longest_transAff_of_dominant {μ ν : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (hν : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.extDemazureMul (D.finWeylAff w₀ * D.transAff μ) (D.finWeylAff w₀ * D.transAff ν) =
      D.finWeylAff w₀ * D.transAff (μ + ν) := by
  let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
  have hanti := D.weylActCoweight_longestElement_antiDominant hμ
  have h1 : D.finWeylAff w₀ * D.transAff μ =
      D.extDemazureMul (D.transAff (D.weylActCoweight w₀ μ)) (D.finWeylAff w₀) := by
    rw [D.finWeylAff_mul_transAff]
    exact (D.extDemazureMul_eq_mul_of_extLength_add
      (D.extLength_transAff_mul_finWeylAff_of_antiDominant hanti w₀)).symm
  have h2 : D.finWeylAff w₀ * D.transAff ν =
      D.extDemazureMul (D.finWeylAff w₀) (D.transAff ν) :=
    (D.extDemazureMul_eq_mul_of_extLength_add
      (D.extLength_finWeylAff_mul_transAff_of_dominant hν w₀)).symm
  have h3 : D.finWeylAff w₀ * D.transAff μ =
      D.extDemazureMul (D.finWeylAff w₀) (D.transAff μ) :=
    (D.extDemazureMul_eq_mul_of_extLength_add
      (D.extLength_finWeylAff_mul_transAff_of_dominant hμ w₀)).symm
  have h4 : D.extDemazureMul (D.transAff μ) (D.transAff ν) = D.transAff (μ + ν) := by
    rw [D.transAff_add]
    exact D.extDemazureMul_eq_mul_of_extLength_add (by
      rw [← D.transAff_add]; exact D.extLength_transAff_add_of_dominant hμ hν)
  have hdom : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (μ + ν) := fun i => by
    rw [dotProduct_add]; linarith [hμ i, hν i]
  have h5 : D.extDemazureMul (D.finWeylAff w₀) (D.transAff (μ + ν)) =
      D.finWeylAff w₀ * D.transAff (μ + ν) :=
    D.extDemazureMul_eq_mul_of_extLength_add
      (D.extLength_finWeylAff_mul_transAff_of_dominant hdom w₀)
  calc
    D.extDemazureMul (D.finWeylAff w₀ * D.transAff μ) (D.finWeylAff w₀ * D.transAff ν)
        = D.extDemazureMul
            (D.extDemazureMul (D.transAff (D.weylActCoweight w₀ μ)) (D.finWeylAff w₀))
            (D.extDemazureMul (D.finWeylAff w₀) (D.transAff ν)) := by rw [← h1, ← h2]
    _ = D.extDemazureMul (D.transAff (D.weylActCoweight w₀ μ))
          (D.extDemazureMul (D.extDemazureMul (D.finWeylAff w₀) (D.finWeylAff w₀))
            (D.transAff ν)) := by
              rw [D.extDemazureMul_assoc, ← D.extDemazureMul_assoc (D.finWeylAff w₀)]
    _ = D.extDemazureMul (D.transAff (D.weylActCoweight w₀ μ))
          (D.extDemazureMul (D.finWeylAff w₀) (D.transAff ν)) := by
            rw [D.extDemazureMul_finWeylAff_longest w₀]
    _ = D.extDemazureMul (D.finWeylAff w₀ * D.transAff μ) (D.transAff ν) := by
            rw [← D.extDemazureMul_assoc, ← h1]
    _ = D.extDemazureMul (D.finWeylAff w₀) (D.extDemazureMul (D.transAff μ) (D.transAff ν)) := by
            rw [h3, D.extDemazureMul_assoc]
    _ = D.finWeylAff w₀ * D.transAff (μ + ν) := by rw [h4, h5]

/-- Two-sided `W_0`-invariance of the Bruhat lower interval `{x | x ≤ w₀ * t_μ}` for dominant `μ`.
-/
theorem extBruhatLE_finWeylAff_mul_iff {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (w₁ w₂ : (t.rationalRootSystem ht).weylGroup) (x : D.extAffineWeylSubgroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.ExtBruhatLE (D.finWeylAff w₁ * x * D.finWeylAff w₂) (D.finWeylAff w₀ * D.transAff μ) ↔
      D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff μ) := by
  let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
  have hanti := D.weylActCoweight_longestElement_antiDominant hμ
  have habs_left : ∀ w : (t.rationalRootSystem ht).weylGroup,
      D.extDemazureMul (D.finWeylAff w) (D.finWeylAff w₀ * D.transAff μ) =
        D.finWeylAff w₀ * D.transAff μ := fun w => by
    have h3 : D.finWeylAff w₀ * D.transAff μ =
        D.extDemazureMul (D.finWeylAff w₀) (D.transAff μ) :=
      (D.extDemazureMul_eq_mul_of_extLength_add
        (D.extLength_finWeylAff_mul_transAff_of_dominant hμ w₀)).symm
    conv_lhs => rw [h3, ← D.extDemazureMul_assoc, D.extDemazureMul_finWeylAff_longest w]
    exact h3.symm
  have habs_right : ∀ w : (t.rationalRootSystem ht).weylGroup,
      D.extDemazureMul (D.finWeylAff w₀ * D.transAff μ) (D.finWeylAff w) =
        D.finWeylAff w₀ * D.transAff μ := fun w => by
    have h1 : D.finWeylAff w₀ * D.transAff μ =
        D.extDemazureMul (D.transAff (D.weylActCoweight w₀ μ)) (D.finWeylAff w₀) := by
      rw [D.finWeylAff_mul_transAff]
      exact (D.extDemazureMul_eq_mul_of_extLength_add
        (D.extLength_transAff_mul_finWeylAff_of_antiDominant hanti w₀)).symm
    conv_lhs => rw [h1, D.extDemazureMul_assoc, D.extDemazureMul_longest_finWeylAff w]
    exact h1.symm
  have himp : ∀ (u₁ u₂ : (t.rationalRootSystem ht).weylGroup) (y : D.extAffineWeylSubgroup),
      D.ExtBruhatLE y (D.finWeylAff w₀ * D.transAff μ) →
      D.ExtBruhatLE (D.finWeylAff u₁ * y * D.finWeylAff u₂) (D.finWeylAff w₀ * D.transAff μ) := by
    intro u₁ u₂ y hy
    have hL : D.ExtBruhatLE (D.finWeylAff u₁ * y) (D.finWeylAff w₀ * D.transAff μ) := by
      rw [extBruhatLE_iff, map_mul]
      refine extendedBruhatLE_trans _ _ _ (extendedBruhatLE_mul_extendedDemazureMul _ _ _ _ _) ?_
      have hm := extendedDemazureMul_mono _ _ _
        (extendedBruhatLE_refl _ _ _ (D.extAffineWeylEquiv (D.finWeylAff u₁)))
        ((D.extBruhatLE_iff _ _).mp hy)
      have hR : extendedDemazureMul (affineCoxeterSystemD t ht) D.alcoveStabToPerm _
          (D.extAffineWeylEquiv (D.finWeylAff u₁))
          (D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ)) =
          D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ) := by
        rw [← extAffineWeylEquiv_extDemazureMul, habs_left u₁]
      rwa [hR] at hm
    rw [extBruhatLE_iff, map_mul]
    refine extendedBruhatLE_trans _ _ _ (extendedBruhatLE_mul_extendedDemazureMul _ _ _ _ _) ?_
    have hm := extendedDemazureMul_mono _ _ _ ((D.extBruhatLE_iff _ _).mp hL)
      (extendedBruhatLE_refl _ _ _ (D.extAffineWeylEquiv (D.finWeylAff u₂)))
    have hR : extendedDemazureMul (affineCoxeterSystemD t ht) D.alcoveStabToPerm _
        (D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ))
        (D.extAffineWeylEquiv (D.finWeylAff u₂)) =
        D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ) := by
      rw [← extAffineWeylEquiv_extDemazureMul, habs_right u₂]
    rwa [hR] at hm
  refine ⟨fun h => ?_, himp w₁ w₂ x⟩
  have h' := himp w₁⁻¹ w₂⁻¹ (D.finWeylAff w₁ * x * D.finWeylAff w₂) h
  have hcancel : D.finWeylAff w₁⁻¹ * (D.finWeylAff w₁ * x * D.finWeylAff w₂) *
      D.finWeylAff w₂⁻¹ = x := by
    simp only [map_inv]; group
  rwa [hcancel] at h'

/-! ### Part 3: Bruhat–Dominance Equivalence -/

private theorem bruhatStep_maxCoord_le {g₁ g₂ : (t.rationalRootSystem ht).affineWeylGroup}
    (hstep : (affineCoxeterSystemD t ht).BruhatStep g₁ g₂)
    (ω : D.alcoveStabSubgroup) (k : Fin t.rank)
    (M : ℚ) (hM : ∀ w : (t.rationalRootSystem ht).weylGroup,
      ratWeylCoweightHom (ht := ht) w ((g₂.1 * ω.1) 0) k ≤ M) :
    ∀ w : (t.rationalRootSystem ht).weylGroup,
      ratWeylCoweightHom (ht := ht) w ((g₁.1 * ω.1) 0) k ≤ M := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨r, hr, hmul, -⟩ := (affineCoxeterSystemD t ht).bruhatStep_iff.mp hstep
  obtain ⟨j₀, k₀, hr_eq⟩ := (isReflection_affineCoxeterSystem_iff P b r).mp hr
  have hjk : ∃ (j : Fin t.numRoots) (c : ℤ),
      b.IsPos j ∧ r.1 = P.affineCoreflection j c := by
    by_cases hj₀ : b.IsPos j₀
    · exact ⟨j₀, k₀, hj₀, hr_eq⟩
    · refine ⟨P.reflectionPerm j₀ j₀, -k₀, ?_, ?_⟩
      · have hh : b.height (P.reflectionPerm j₀ j₀) = -b.height j₀ := by
          rw [b.height_reflectionPerm, P.pairingIn_same]; ring
        rw [b.isPos_iff] at hj₀ ⊢
        have hne := b.height_ne_zero j₀
        omega
      · rw [affineCoreflection_reflectionPerm_self, hr_eq]
  obtain ⟨j, c, hjpos, hr_eq⟩ := hjk
  have hg₁_eq : g₁ =
      ⟨P.affineCoreflection j c, P.affineCoreflection_mem_affineWeylGroup j c⟩ * g₂ := by
    apply Subtype.ext
    rw [hmul, Subgroup.coe_mul, Subgroup.coe_mul, hr_eq, ← mul_assoc,
      P.affineCoreflection_mul_self, one_mul]
  have hstep' : (affineCoxeterSystem P b).BruhatStep
      (⟨P.affineCoreflection j c, P.affineCoreflection_mem_affineWeylGroup j c⟩ * g₂) g₂ := by
    rw [← hg₁_eq]; exact hstep
  have hsep_g₂ := (bruhatStep_affineCoreflection_mul_iff P b g₂ j c).mp hstep'
  set x₀ := alcoveBasepoint P b
  have hx₀ := alcoveBasepoint_mem P b
  set y : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) := g₂.1 * ω.1
  have hy_ext : y ∈ P.extendedAffineWeylGroup :=
    mul_mem (P.affineWeylGroup_le_extendedAffineWeylGroup g₂.2)
      (D.mem_extAffineWeylSubgroup_iff.mp (D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2)).1
  have hsep_y : (P.root' j x₀ - (c : ℚ)) * (P.root' j (y x₀) - (c : ℚ)) < 0 := by
    have hωx₀ : ω.1 x₀ ∈ RootPairing.fundamentalAlcove P b :=
      ((P.mem_fundamentalAlcoveStabilizer b).mp
        (D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer ω.2)).2 ▸ Set.mem_image_of_mem _ hx₀
    have hsame := (RootPairing.mem_fundamentalAlcove_iff_of_mem hx₀).mp hωx₀
    have hiff := P.intCast_lt_root'_apply_iff_of_mem_extendedAffineWeylGroup
      (P.affineWeylGroup_le_extendedAffineWeylGroup g₂.2) (fun j' m => (hsame j' m).1) j c
    have hreg2 := P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup
      (P.affineWeylGroup_le_extendedAffineWeylGroup g₂.2)
      (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hωx₀) j c
    rcases mul_neg_iff.mp hsep_g₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mul_neg_of_pos_of_neg h1 ?_
      have hnot : ¬ ((c : ℚ) < P.root' j (g₂.1 x₀)) := by linarith
      have hnot' : ¬ ((c : ℚ) < P.root' j (y x₀)) := fun h => hnot (hiff.mp h)
      have hlt : P.root' j (y x₀) < (c : ℚ) := lt_of_le_of_ne (not_lt.mp hnot') hreg2
      linarith
    · refine mul_neg_of_neg_of_pos h1 ?_
      have hgt : (c : ℚ) < P.root' j (g₂.1 x₀) := by linarith
      have hgt' : (c : ℚ) < P.root' j (y x₀) := hiff.mpr hgt
      linarith
  have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ j hjpos
  have hy_decomp : P.root' j (y x₀) = P.root' j (y.linear x₀) + P.root' j (y 0) := by
    rw [AffineEquiv.apply_eq_linear_add y x₀, map_add]
  obtain ⟨m, hm⟩ := P.mem_coweightLattice.mp (P.mem_extendedAffineWeylGroup_iff.mp hy_ext).2 j
  obtain ⟨j', hj'⟩ := P.exists_root'_apply_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp hy_ext).1 j
  have hε_lo : -1 < P.root' j (y.linear x₀) := by
    rw [hj']; exact RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ j'
  have hε_hi : P.root' j (y.linear x₀) < 1 := by
    rw [hj']; exact RootPairing.root'_lt_one_of_mem_fundamentalAlcove hx₀ j'
  have hbetween : (m ≤ c ∧ c ≤ 0) ∨ (1 ≤ c ∧ c ≤ m) := by
    rcases le_or_gt c 0 with hc | hc
    · left
      have hc0 : (c : ℚ) ≤ 0 := by exact_mod_cast hc
      have hpos1 : 0 < P.root' j x₀ - (c : ℚ) := by linarith
      have hneg2 : P.root' j (y x₀) - (c : ℚ) < 0 :=
        (mul_neg_iff.mp hsep_y).resolve_right (fun h => by linarith) |>.2
      have hmlt : (m : ℚ) - 1 < (c : ℚ) := by rw [hy_decomp, hm] at hneg2; linarith
      have hm_int : m - 1 < c := by exact_mod_cast hmlt
      exact ⟨by omega, hc⟩
    · right
      have hc1 : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ c by omega)
      have hneg1 : P.root' j x₀ - (c : ℚ) < 0 := by linarith
      have hpos2 : 0 < P.root' j (y x₀) - (c : ℚ) :=
        (mul_neg_iff.mp hsep_y).resolve_left (fun h => by linarith) |>.2
      have hclt : (c : ℚ) < (m : ℚ) + 1 := by rw [hy_decomp, hm] at hpos2; linarith
      have hc_int : c < m + 1 := by exact_mod_cast hclt
      exact ⟨by omega, by omega⟩
  have hg₁0 : (g₁.1 * ω.1) 0 = P.affineCoreflection j c (y 0) := by
    rw [hg₁_eq, Subgroup.coe_mul, mul_assoc]
    rfl
  intro w
  rw [hg₁0]
  by_cases hm0 : m = 0
  · have hc0 : c = 0 := by omega
    rw [P.affineCoreflection_apply_eq_sub, hm, hm0, hc0, Int.cast_zero, sub_zero, zero_smul,
      sub_zero]
    exact hM w
  · set q : ℚ := ((m - c : ℤ) : ℚ) / (m : ℚ)
    have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hq0 : 0 ≤ q := by
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg_of_nonpos (by exact_mod_cast (show m - c ≤ 0 by omega))
          (by exact_mod_cast (show m ≤ 0 by omega))
      · exact div_nonneg (by exact_mod_cast (show 0 ≤ m - c by omega))
          (by exact_mod_cast (show 0 ≤ m by omega))
    have hq1 : q ≤ 1 := by
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmneg : (m : ℚ) < 0 := by exact_mod_cast (show m < 0 by omega)
        dsimp only [q]
        rw [div_le_iff_of_neg hmneg]
        have : (m : ℚ) ≤ ((m - c : ℤ) : ℚ) := by exact_mod_cast (show m ≤ m - c by omega)
        linarith
      · have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
        rw [div_le_one hmpos]
        exact_mod_cast (show m - c ≤ m by omega)
    have hconv : P.affineCoreflection j c (y 0) =
        (1 - q) • (y 0) + q • P.coreflection j (y 0) := by
      rw [P.affineCoreflection_apply_eq_sub, P.coreflection_apply, hm, sub_smul (1 : ℚ) q,
        one_smul, smul_sub, sub_smul, smul_smul]
      have hqm : q * (m : ℚ) = (m : ℚ) - (c : ℚ) := by
        dsimp only [q]; push_cast; rw [div_mul_cancel₀ _ hm_ne]
      rw [hqm]
      module
    rw [hconv, map_add, map_smul, map_smul, ← ratWeylCoweightHom_ofIdx (ht := ht) j,
      ← mul_apply_eq_comp, ← map_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hM w
    have h2 := hM (w * RootPairing.weylGroup.ofIdx P j)
    nlinarith

private theorem bruhatLE_maxCoord_le {g₁ g₂ : (t.rationalRootSystem ht).affineWeylGroup}
    (hle : (affineCoxeterSystemD t ht).BruhatLE g₁ g₂)
    (ω : D.alcoveStabSubgroup) (k : Fin t.rank)
    (M : ℚ) (hM : ∀ w : (t.rationalRootSystem ht).weylGroup,
      ratWeylCoweightHom (ht := ht) w ((g₂.1 * ω.1) 0) k ≤ M) :
    ∀ w : (t.rationalRootSystem ht).weylGroup,
      ratWeylCoweightHom (ht := ht) w ((g₁.1 * ω.1) 0) k ≤ M := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at hle
  induction hle using Relation.ReflTransGen.head_induction_on with
  | refl => exact hM
  | head hstep _ ih => exact D.bruhatStep_maxCoord_le hstep ω k M ih

private theorem coroot_descent_extBruhatLE {μ z : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (hz : D.ExtBruhatLE (D.transAff z)
      (D.finWeylAff (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) *
        D.transAff μ))
    {i : Fin t.rank} (hpos : 1 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ z) :
    D.ExtBruhatLE (D.transAff (z - D.simpleCorootCoord i))
      (D.finWeylAff (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) *
        D.transAff μ) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  let j := t.simpleIndex ht i
  set g := (D.extAffineWeylEquiv (D.transAff z)).left
  set ω := (D.extAffineWeylEquiv (D.transAff z)).right
  have hgx : g.1 * ω.1 = (D.transAff z).1 := D.extAffineWeylEquiv_coe_mul (D.transAff z)
  let r : P.affineWeylGroup :=
    ⟨P.affineCoreflection j 1, P.affineCoreflection_mem_affineWeylGroup j 1⟩
  have hstep : (affineCoxeterSystemD t ht).BruhatStep (r * g) g := by
    change (affineCoxeterSystem P b).BruhatStep (r * g) g
    refine (bruhatStep_affineCoreflection_mul_iff P b g j 1).mpr ?_
    set x₀ := alcoveBasepoint P b
    have hx₀ := alcoveBasepoint_mem P b
    have hjpos : b.IsPos j := b.isPos_of_mem_support (t.simpleIndex_mem_support (ht := ht) i)
    have h01 := RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ j hjpos
    have hωx₀ : ω.1 x₀ ∈ RootPairing.fundamentalAlcove P b :=
      ((P.mem_fundamentalAlcoveStabilizer b).mp
        (D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer ω.2)).2 ▸ Set.mem_image_of_mem _ hx₀
    have hsame := (RootPairing.mem_fundamentalAlcove_iff_of_mem hx₀).mp hωx₀
    have hiff := P.intCast_lt_root'_apply_iff_of_mem_extendedAffineWeylGroup
      (P.affineWeylGroup_le_extendedAffineWeylGroup g.2) (fun j' m => (hsame j' m).1) j 1
    have h1lt : (1 : ℚ) < P.root' j (g.1 (ω.1 x₀)) := by
      have happ : g.1 (ω.1 x₀) = x₀ + D.coweightEmbed z := by
        change (g.1 * ω.1) x₀ = _
        rw [hgx, coe_transAff, AffineEquiv.constVAdd_apply, vadd_eq_add, add_comm]
      rw [happ, map_add, D.root'_coweightEmbed]
      have hposq : (1 : ℚ) ≤ ((D.coordinateRoot j ⬝ᵥ z : ℤ) : ℚ) := by exact_mod_cast hpos
      linarith
    have h1lt_g : (1 : ℚ) < P.root' j (g.1 x₀) := by
      simpa using hiff.mp (by simpa using h1lt)
    rw [Int.cast_one]
    exact mul_neg_of_neg_of_pos (by linarith [h01.2]) (by linarith)
  have hrz_le_z : D.ExtBruhatLE
      (⟨r.1, D.affineWeylGroup_le_extAffineWeylSubgroup r.2⟩ * D.transAff z) (D.transAff z) := by
    rw [extBruhatLE_iff, map_mul, D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup r,
      extendedBruhatLE_iff]
    refine ⟨by simp, ?_⟩
    simpa [g] using hstep.bruhatLE
  have hrz_le : D.ExtBruhatLE
      (⟨r.1, D.affineWeylGroup_le_extAffineWeylSubgroup r.2⟩ * D.transAff z)
      (D.finWeylAff w₀ * D.transAff μ) :=
    (D.extBruhatLE_iff _ _).mpr <|
      extendedBruhatLE_trans _ _ _ ((D.extBruhatLE_iff _ _).mp hrz_le_z)
        ((D.extBruhatLE_iff _ _).mp hz)
  have hmul_eq : D.finWeylAff (RootPairing.weylGroup.ofIdx P j) *
      (⟨r.1, D.affineWeylGroup_le_extAffineWeylSubgroup r.2⟩ * D.transAff z) * D.finWeylAff 1 =
      D.transAff (z - D.simpleCorootCoord i) := by
    apply Subtype.ext
    rw [map_one, mul_one, ← mul_assoc]
    have hprod : (D.finWeylAff (RootPairing.weylGroup.ofIdx P j) *
        ⟨r.1, D.affineWeylGroup_le_extAffineWeylSubgroup r.2⟩).1 =
        (D.transAff (-D.simpleCorootCoord i)).1 := by
      simp only [Subgroup.coe_mul, coe_finWeylAff, coe_transAff, r]
      rw [ratWeylCoweightHom_ofIdx (ht := ht) j, ← P.affineCoreflection_zero j,
        P.affineCoreflection_mul_affineCoreflection, zero_sub, neg_one_smul, map_neg,
        D.coweightEmbed_simpleCorootCoord]
    simp only [Subgroup.coe_mul, hprod]
    rw [show (D.transAff (-D.simpleCorootCoord i)).1 * (D.transAff z).1 =
      (D.transAff (-D.simpleCorootCoord i + z)).1 by rw [D.transAff_add]; rfl,
      neg_add_eq_sub]
  rw [← hmul_eq]
  exact (D.extBruhatLE_finWeylAff_mul_iff hμ _ _ _).mpr hrz_le

/-- **Bruhat–dominance equivalence (dominant form)**: for dominant `μ` and any `x ∈ W_D`,
`x ≤ w₀ * t_μ` holds in `ExtBruhatLE` iff `x ∈ W_0 * t_ν * W_0` for some dominant `ν` with
`μ - ν ∈ Q_+^∨`. -/
theorem extBruhatLE_longest_transAff_iff_dominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ)
    (x : D.extAffineWeylSubgroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff μ) ↔
      ∃ ν : Fin t.rank → ℤ,
        (∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) ∧
        μ - ν ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) ∧
        ∃ w₁ w₂ : (t.rationalRootSystem ht).weylGroup,
          x = D.finWeylAff w₁ * D.transAff ν * D.finWeylAff w₂ := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let w₀ := TauCeti.longestElement P b
  constructor
  · intro hle
    obtain ⟨⟨μ', hμ'⟩, ⟨w₁, w₂, hx⟩, -⟩ := D.existsUnique_antiDominant_doubleCoset x
    set ν := -μ'
    have hν : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν := fun i => by
      simp only [ν, dotProduct_neg]; linarith [hμ' i]
    have hx' : x = D.finWeylAff w₁ * D.transAff ν * D.finWeylAff w₂ := hx
    refine ⟨ν, hν, ?_, w₁, w₂, hx'⟩
    have htν_le : D.ExtBruhatLE (D.transAff ν) (D.finWeylAff w₀ * D.transAff μ) :=
      (D.extBruhatLE_finWeylAff_mul_iff hμ w₁ w₂ (D.transAff ν)).mp (hx' ▸ hle)
    obtain ⟨hright, hleft⟩ := (extendedBruhatLE_iff _ _ _).mp ((D.extBruhatLE_iff _ _).mp htν_le)
    have hspan : D.coweightEmbed (μ - ν) ∈ P.corootSpan ℤ := by
      have hw₀_right : (D.extAffineWeylEquiv (D.finWeylAff w₀)).right = 1 := by
        have hsub : D.finWeylAff w₀ =
            ⟨(D.finWeylAff w₀).1,
              D.affineWeylGroup_le_extAffineWeylSubgroup (D.finWeylAff_mem_affineWeylGroup w₀)⟩ :=
          Subtype.ext rfl
        conv_lhs => rw [hsub]
        simpa using congrArg SemidirectProduct.right
          (D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup
            ⟨(D.finWeylAff w₀).1, D.finWeylAff_mem_affineWeylGroup w₀⟩)
      have hμ_right : (D.extAffineWeylEquiv (D.transAff μ)).right =
          (D.extAffineWeylEquiv (D.transAff ν)).right := by
        rw [hright, map_mul, SemidirectProduct.mul_right, hw₀_right, one_mul]
      have hsub_right : (D.extAffineWeylEquiv (D.transAff (μ - ν))).right = 1 := by
        rw [sub_eq_add_neg, D.transAff_add, D.transAff_neg, map_mul, map_inv,
          SemidirectProduct.mul_right, SemidirectProduct.inv_right, hμ_right, mul_inv_cancel]
      have hmul := D.extAffineWeylEquiv_coe_mul (D.transAff (μ - ν))
      rw [hsub_right, OneMemClass.coe_one, mul_one] at hmul
      have hmem : (D.transAff (μ - ν)).1 ∈ P.affineWeylGroup := by
        rw [← hmul]; exact (D.extAffineWeylEquiv _).left.2
      exact (P.mem_affineWeylGroup_iff.mp hmem).2 |> fun h0 => by
        simpa [coe_transAff] using h0
    have hnn : ∀ k : Fin t.rank, 0 ≤ D.coweightEmbed (μ - ν) k := by
      intro k
      have hμq : ∀ i, 0 ≤ P.root' (t.simpleIndex ht i) (D.coweightEmbed μ) := fun i => by
        rw [D.root'_coweightEmbed]; exact_mod_cast hμ i
      have hbound : ∀ w : P.weylGroup,
          ratWeylCoweightHom (ht := ht) w
            (((D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ)).left.1 *
              (D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ)).right.1) 0) k ≤
            D.coweightEmbed μ k := by
        intro w
        rw [D.extAffineWeylEquiv_coe_mul]
        have h0 : (D.finWeylAff w₀ * D.transAff μ).1 0 =
            ratWeylCoweightHom (ht := ht) w₀ (D.coweightEmbed μ) := by simp
        rw [h0, ← mul_apply_eq_comp, ← map_mul]
        exact ratWeylCoweightHom_apply_le_of_dominant (ht := ht) hμq (w * w₀) k
      have hres := D.bruhatLE_maxCoord_le hleft
        (D.extAffineWeylEquiv (D.finWeylAff w₀ * D.transAff μ)).right k
        (D.coweightEmbed μ k) hbound 1
      rw [← hright, D.extAffineWeylEquiv_coe_mul] at hres
      have hν0 : (D.transAff ν).1 0 = D.coweightEmbed ν := by simp
      rw [hν0, map_one, FunLike.coe_one_eq_id, id_eq] at hres
      rw [map_sub, Pi.sub_apply]
      linarith
    exact D.mem_posCorootCone_of_mem_corootSpan_of_nonneg hspan hnn
  · rintro ⟨ν, hν, hcone, w₁, w₂, rfl⟩
    refine (D.extBruhatLE_finWeylAff_mul_iff hμ w₁ w₂ (D.transAff ν)).mpr ?_
    obtain ⟨c₀, hc₀⟩ := (D.mem_posCorootCone_iff_exists_nat_sum _).mp hcone
    let S : ℕ → Prop := fun n =>
      ∃ c : Fin t.rank → ℕ, (∑ i, c i) = n ∧
        D.ExtBruhatLE (D.transAff (ν + ∑ i, (c i : ℤ) • D.simpleCorootCoord i))
          (D.finWeylAff w₀ * D.transAff μ)
    have hS_ne : ∃ n, S n := by
      refine ⟨∑ i, c₀ i, c₀, rfl, ?_⟩
      have heq : ν + ∑ i, (c₀ i : ℤ) • D.simpleCorootCoord i = μ := by
        rw [← hc₀]; abel
      rw [heq]
      exact (D.extBruhatLE_finWeylAff_mul_iff hμ w₀ 1 (D.transAff μ)).mp
        (by simpa [D.extBruhatLE_iff] using extendedBruhatLE_refl _ _ _ _)
    classical
    let n₀ := Nat.find hS_ne
    obtain ⟨c, hcsum, hc_le⟩ := Nat.find_spec hS_ne
    by_cases hn₀ : n₀ = 0
    · have hc0 : ∀ i, c i = 0 := fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (hcsum.trans hn₀).le)
      have heq : ν + ∑ i, (c i : ℤ) • D.simpleCorootCoord i = ν := by
        simp [hc0]
      rwa [heq] at hc_le
    · exfalso
      let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
      let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
      let B : (Fin t.rank → ℚ) → (Fin t.rank → ℚ) → ℚ := fun x₁ x₂ =>
        ∑ u : P.weylGroup, (ratWeylCoweightHom (ht := ht) u x₁) ⬝ᵥ
          (ratWeylCoweightHom (ht := ht) u x₂)
      have hB_inv : ∀ (u : P.weylGroup) (x₁ x₂ : Fin t.rank → ℚ),
          B (ratWeylCoweightHom (ht := ht) u x₁) (ratWeylCoweightHom (ht := ht) u x₂) =
            B x₁ x₂ := by
        intro u x₁ x₂
        simp only [B]
        refine Finset.sum_bij (fun w _ => w * u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h)
          (fun w _ => ⟨w * u⁻¹, Finset.mem_univ _, by group⟩)
          fun w _ => by simp [map_mul, mul_apply_eq_comp]
      have hB_add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
        simp only [B, map_add, add_dotProduct, Finset.sum_add_distrib]
      have hB_smul_left : ∀ (q : ℚ) x y, B (q • x) y = q * B x y := fun q x y => by
        simp only [B, map_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
      have hB_smul_right : ∀ (q : ℚ) x y, B x (q • y) = q * B x y := fun q x y => by
        simp only [B, map_smul, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      have hB_sum_right : ∀ x (f : Fin t.rank → Fin t.rank → ℚ),
          B x (∑ i, f i) = ∑ i, B x (f i) := fun x f => by
        simp only [B, map_sum, dotProduct_sum]
        exact Finset.sum_comm
      have hB_pos : ∀ x : Fin t.rank → ℚ, x ≠ 0 → 0 < B x x := by
        intro x hx
        have hterm_nn : ∀ u : P.weylGroup,
            0 ≤ (ratWeylCoweightHom (ht := ht) u x) ⬝ᵥ (ratWeylCoweightHom (ht := ht) u x) := by
          intro u
          simp only [dotProduct]
          exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
        have h1pos : 0 < (ratWeylCoweightHom (ht := ht) 1 x) ⬝ᵥ
            (ratWeylCoweightHom (ht := ht) 1 x) := by
          simp only [map_one, FunLike.coe_one_eq_id, id_eq, dotProduct]
          obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
            ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
        have hle1 := Finset.single_le_sum (fun u _ => hterm_nn u)
          (Finset.mem_univ (1 : P.weylGroup))
        linarith
      have hB_coroot : ∀ (x : Fin t.rank → ℚ) (i : Fin t.rank),
          2 * B x (P.coroot (t.simpleIndex ht i)) =
            P.root' (t.simpleIndex ht i) x *
              B (P.coroot (t.simpleIndex ht i)) (P.coroot (t.simpleIndex ht i)) := by
        intro x i
        let s := RootPairing.weylGroup.ofIdx P (t.simpleIndex ht i)
        have h1 := hB_inv s x (P.coroot (t.simpleIndex ht i))
        rw [ratWeylCoweightHom_ofIdx, P.coreflection_apply, P.coreflection_apply_self] at h1
        have hneg : ∀ a b' : Fin t.rank → ℚ, B a (-b') = -B a b' := fun a b' => by
          simpa using hB_smul_right (-1) a b'
        have hsub : ∀ a b' c' : Fin t.rank → ℚ,
            B (a - b') c' = B a c' - B b' c' := fun a b' c' => by
          rw [sub_eq_add_neg, hB_add_left, show -b' = (-1 : ℚ) • b' by simp, hB_smul_left]
          ring
        rw [hneg, hsub, hB_smul_left] at h1
        linarith
      set yZ : Fin t.rank → ℤ := ∑ i, (c i : ℤ) • D.simpleCorootCoord i
      set zZ : Fin t.rank → ℤ := ν + yZ
      have hy_eq : D.coweightEmbed yZ =
          ∑ i : Fin t.rank, (c i : ℚ) • P.coroot (t.simpleIndex ht i) := by
        simp only [yZ, map_sum, map_zsmul, D.coweightEmbed_simpleCorootCoord]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
      have hy_ne : D.coweightEmbed yZ ≠ 0 := by
        have hex : ∃ i, 0 < c i := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i, c i = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
          exact hn₀ (hcsum.symm.trans h0)
        obtain ⟨i₀, hi₀⟩ := hex
        intro h0
        have hi := congrFun (hy_eq.symm.trans h0) i₀
        simp only [P, Finset.sum_apply, Pi.smul_apply,
          coroot_rationalRootSystem_simpleIndex (ht := ht), Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
        have : (c i₀ : ℚ) > 0 := by exact_mod_cast hi₀
        linarith
      have hByy : 0 < B (D.coweightEmbed yZ) (D.coweightEmbed yZ) := hB_pos _ hy_ne
      have hBνy : 0 ≤ B (D.coweightEmbed ν) (D.coweightEmbed yZ) := by
        rw [hy_eq, hB_sum_right]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [hB_smul_right]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hcor_ne : P.coroot (t.simpleIndex ht i) ≠ 0 := by
          intro h0
          have := congrFun h0 i
          rw [coroot_rationalRootSystem_simpleIndex (ht := ht)] at this
          simp at this
        have hcor_pos := hB_pos _ hcor_ne
        have hrel := hB_coroot (D.coweightEmbed ν) i
        rw [D.root'_coweightEmbed] at hrel
        have hνq : (0 : ℚ) ≤ ((D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν : ℤ) : ℚ) := by
          exact_mod_cast hν i
        nlinarith
      have hBzy : 0 < B (D.coweightEmbed zZ) (D.coweightEmbed yZ) := by
        rw [show zZ = ν + yZ from rfl, map_add, hB_add_left]
        linarith
      rw [hy_eq, hB_sum_right] at hBzy
      have hex_i : ∃ i : Fin t.rank,
          0 < (c i : ℚ) * B (D.coweightEmbed zZ) (P.coroot (t.simpleIndex ht i)) := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ i : Fin t.rank,
            B (D.coweightEmbed zZ) ((c i : ℚ) • P.coroot (t.simpleIndex ht i)) ≤ 0 := by
          refine Finset.sum_nonpos fun i _ => ?_
          rw [hB_smul_right]
          exact hall i
        linarith
      obtain ⟨i, hi⟩ := hex_i
      have hci_pos : 0 < c i := by
        by_contra h0
        have hc0 : c i = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
        simp [hc0] at hi
      have hBzi_pos : 0 < B (D.coweightEmbed zZ) (P.coroot (t.simpleIndex ht i)) := by
        have hcq : (0 : ℚ) < (c i : ℚ) := by exact_mod_cast hci_pos
        exact pos_of_mul_pos_right hi hcq.le
      have hdot_pos : 1 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ zZ := by
        have hcor_ne : P.coroot (t.simpleIndex ht i) ≠ 0 := by
          intro h0
          have := congrFun h0 i
          rw [coroot_rationalRootSystem_simpleIndex (ht := ht)] at this
          simp at this
        have hcor_pos := hB_pos _ hcor_ne
        have hrel := hB_coroot (D.coweightEmbed zZ) i
        rw [D.root'_coweightEmbed] at hrel
        have hqpos : (0 : ℚ) < ((D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ zZ : ℤ) : ℚ) := by
          nlinarith
        have hzpos : (0 : ℤ) < D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ zZ := by
          exact_mod_cast hqpos
        omega
      have hdesc := D.coroot_descent_extBruhatLE hμ hc_le hdot_pos
      let c' : Fin t.rank → ℕ := Function.update c i (c i - 1)
      have hc'_sum : ∑ k : Fin t.rank, c' k = n₀ - 1 := by
        rw [← Finset.add_sum_erase _ c (Finset.mem_univ i)] at hcsum
        rw [← Finset.add_sum_erase _ c' (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, c' k = ∑ k ∈ Finset.univ.erase i, c k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ c
        rw [hrest, show c' i = c i - 1 from Function.update_self i (c i - 1) c]
        omega
      have hz'_eq : ν + ∑ k, (c' k : ℤ) • D.simpleCorootCoord k =
          zZ - D.simpleCorootCoord i := by
        have hsum_eq : ∑ k : Fin t.rank, (c' k : ℤ) • D.simpleCorootCoord k =
            yZ - D.simpleCorootCoord i := by
          dsimp only [yZ]
          rw [← Finset.add_sum_erase _ (fun k => (c' k : ℤ) • D.simpleCorootCoord k)
              (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun k => (c k : ℤ) • D.simpleCorootCoord k)
              (Finset.mem_univ i)]
          have hrest : ∑ k ∈ Finset.univ.erase i, (c' k : ℤ) • D.simpleCorootCoord k =
              ∑ k ∈ Finset.univ.erase i, (c k : ℤ) • D.simpleCorootCoord k :=
            Finset.sum_congr rfl fun k hk => by
              rw [show c' k = c k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ c]
          rw [hrest, show c' i = c i - 1 from Function.update_self i (c i - 1) c,
            Nat.cast_sub hci_pos, Nat.cast_one, sub_smul, one_smul]
          abel
        rw [hsum_eq, show zZ = ν + yZ from rfl]
        abel
      have hS_lt : S (n₀ - 1) := ⟨c', hc'_sum, hz'_eq.symm ▸ hdesc⟩
      exact Nat.find_min hS_ne (show n₀ - 1 < n₀ by omega) hS_lt

/-- **Bruhat–dominance equivalence (anti-dominant form)**: for anti-dominant `μ` and `x ∈ W_D`,
`x ≤ w₀ * t_{-μ}` holds in `ExtBruhatLE` iff `x ∈ W_0 * t_{-lam} * W_0` for some anti-dominant
`lam` with `lam - μ ∈ Q_+^∨`. -/
theorem extBruhatLE_longest_transAff_iff_antiDominant {μ : Fin t.rank → ℤ}
    (hμ : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0)
    (x : D.extAffineWeylSubgroup) :
    let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
    D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff (-μ)) ↔
      ∃ lam : Fin t.rank → ℤ,
        (∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ lam ≤ 0) ∧
        lam - μ ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) ∧
        ∃ w₁ w₂ : (t.rationalRootSystem ht).weylGroup,
          x = D.finWeylAff w₁ * D.transAff (-lam) * D.finWeylAff w₂ := by
  have hdom : ∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-μ) := fun i => by
    rw [dotProduct_neg]; linarith [hμ i]
  have hiff := D.extBruhatLE_longest_transAff_iff_dominant hdom x
  dsimp only at hiff ⊢
  rw [hiff]
  constructor
  · rintro ⟨ν, hν, hcone, w₁, w₂, hx⟩
    refine ⟨-ν, fun i => by rw [dotProduct_neg]; linarith [hν i], ?_, w₁, w₂, ?_⟩
    · simpa [sub_eq_add_neg, add_comm] using hcone
    · simpa using hx
  · rintro ⟨lam, hlam, hcone, w₁, w₂, hx⟩
    refine ⟨-lam, fun i => by rw [dotProduct_neg]; linarith [hlam i], ?_, w₁, w₂, hx⟩
    simpa [sub_eq_add_neg, add_comm] using hcone

end AffineDominance

end TauCeti.DynkinType.ChevalleyDatum
