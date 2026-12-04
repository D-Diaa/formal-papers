module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.KatzMiddleConvolution.MiddleConvOp

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Range-Restriction Conjugacy and Middle-Convolution Inversion

This module proves the two structural theorems that drive Katz's rank-reduction invariants and
physical rigidity induction for the Dettweiler–Reiter middle-convolution quotient:

* `endConjugate_range_of_ker_eq`: general first-isomorphism-theorem range-restriction conjugacy;
* `mcQuotient_range_sub_one_conj`: at each finite puncture `k < n`, `mcQuotientEnd g μ k`
  restricted to `range(G'_k - 1)` is conjugate to `μ • g_k` restricted to `range(μ g_k - μ • 1)`;
* `mcQuotient_range_prod_sub_mu_conj`: at infinity, the product `P' = G'_0 ⋯ G'_{n-1}` restricted
  to `range(P' - μ • 1)` is conjugate to `μ • P_g` restricted to `range(μ P_g - 1)`;
* `mc_inversion_equiv`: for irreducible `g` of rank `2 ≤ r`, `μ ≠ 1`, `1 ≤ n`, exact inversion
  `MC_{μ⁻¹}(MC_μ(g)) ≃ g` as equivariant `E`-linear equivalence.

All theorems are proved unconditionally under standard Lean axioms.

## References

* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, Theorem 2.6, Lemma 2.9, & Section 3,
  DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset Matrix

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Range-Restriction Conjugacies at Finite Punctures and Infinity -/

/-- General first-isomorphism-theorem helper for range-restriction conjugacy: if `φ : V →ₗ W`
intertwines `f` and `F` with `range φ = range (F - c₁ • 1)` and `ker φ = ker (f - c₂ • 1)`, then
`F|_{range(F - c₁ • 1)}` is conjugate to `f|_{range(f - c₂ • 1)}`. -/
theorem endConjugate_range_of_ker_eq {E V W : Type*} [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {f : Module.End E V} {F : Module.End E W} {c₁ c₂ : E}
    (φ : V →ₗ[E] W)
    (hcomm : φ.comp f = F.comp φ)
    (hrange : LinearMap.range φ = LinearMap.range (F - c₁ • 1))
    (hker : LinearMap.ker φ = LinearMap.ker (f - c₂ • 1)) :
    EndConjugate (F.restrict (mapsTo_range_sub_smul F c₁))
      (f.restrict (mapsTo_range_sub_smul f c₂)) := by
  let e1 : (V ⧸ LinearMap.ker φ) ≃ₗ[E] LinearMap.range (F - c₁ • 1) :=
    φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  let e2 : (V ⧸ LinearMap.ker φ) ≃ₗ[E] LinearMap.range (f - c₂ • 1) :=
    (Submodule.quotEquivOfEq _ _ hker).trans (f - c₂ • 1).quotKerEquivRange
  let e : LinearMap.range (F - c₁ • 1) ≃ₗ[E] LinearMap.range (f - c₂ • 1) :=
    e1.symm.trans e2
  have he_apply : ∀ v : V,
      e ⟨φ v, hrange ▸ LinearMap.mem_range_self φ v⟩ =
        ⟨(f - c₂ • 1) v, LinearMap.mem_range_self _ v⟩ := by
    intro v
    have h1 : e1 (Submodule.Quotient.mk v) =
        ⟨φ v, hrange ▸ LinearMap.mem_range_self φ v⟩ := rfl
    have h2 : e2 (Submodule.Quotient.mk v) =
        ⟨(f - c₂ • 1) v, LinearMap.mem_range_self _ v⟩ := rfl
    simp only [e, LinearEquiv.trans_apply, ← h1, e1.symm_apply_apply, h2]
  refine ⟨e, ?_⟩
  ext ⟨w, hw⟩
  have hw' : w ∈ LinearMap.range φ := hrange.symm ▸ hw
  obtain ⟨v, rfl⟩ := hw'
  have hFφ : F (φ v) = φ (f v) := (congrArg (fun T ↦ T v) hcomm).symm
  have hlhs :
      (e.toLinearMap.comp (F.restrict (mapsTo_range_sub_smul F c₁))) ⟨φ v, hw⟩ =
        ⟨(f - c₂ • 1) (f v), LinearMap.mem_range_self _ (f v)⟩ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrict_apply]
    have hsub : (⟨F (φ v), mapsTo_range_sub_smul F c₁ _ hw⟩ : LinearMap.range (F - c₁ • 1)) =
        ⟨φ (f v), hrange ▸ LinearMap.mem_range_self φ (f v)⟩ := Subtype.ext hFφ
    rw [hsub, he_apply (f v)]
  have hrhs :
      ((f.restrict (mapsTo_range_sub_smul f c₂)).comp e.toLinearMap) ⟨φ v, hw⟩ =
        ⟨f ((f - c₂ • 1) v), mapsTo_range_sub_smul f c₂ _ (LinearMap.mem_range_self _ v)⟩ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have heq : (⟨φ v, hw⟩ : LinearMap.range (F - c₁ • 1)) =
        ⟨φ v, hrange ▸ LinearMap.mem_range_self φ v⟩ := rfl
    rw [heq, he_apply v]
    rfl
  change ((e.toLinearMap.comp (F.restrict (mapsTo_range_sub_smul F c₁))) ⟨φ v, hw⟩).1 =
    (((f.restrict (mapsTo_range_sub_smul f c₂)).comp e.toLinearMap) ⟨φ v, hw⟩).1
  rw [hlhs, hrhs]
  simp [Module.End.one_eq_id, map_sub, map_smul]

/-- An irreducible tuple of rank `2 ≤ r` has no nonzero simultaneous eigenvector. -/
theorem eq_zero_of_all_smul_of_irreducible {E : Type*} [Field E] {m r : ℕ}
    {g : Fin m → GL (Fin r) E} (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r)
    {v : Fin r → E} {c : Fin m → E}
    (hv : ∀ i : Fin m, (g i : Matrix (Fin r) (Fin r) E).mulVec v = c i • v) :
    v = 0 := by
  by_contra hne
  let L : Submodule E (Fin r → E) := Submodule.span E {v}
  have hLinv : ∀ i : Fin m, ∀ x ∈ L, (g i : Matrix (Fin r) (Fin r) E).mulVec x ∈ L := by
    intro i x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [Matrix.mulVec_smul, hv i, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rcases hirr.2 L hLinv with hbot | htop
  · have hv0 : v ∈ (⊥ : Submodule E (Fin r → E)) := hbot ▸ Submodule.subset_span rfl
    exact hne ((Submodule.mem_bot E).mp hv0)
  · have hdimL : Module.finrank E L ≤ 1 := le_of_eq (finrank_span_singleton hne)
    have hdimTop : Module.finrank E L = r := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega

/-- Key intersection lemma at finite puncture `k < n`: for irreducible `g` of rank `2 ≤ r`,
`μ ≠ 1`, `1 ≤ n`, a single-coordinate vector `Pi.single k u` lies in `K ⊔ L` if and only if
`g k *ᵥ u = u`. -/
theorem single_mem_mcReduced_iff {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r)
    {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n) (k : Fin n) (u : Fin r → E) :
    LinearMap.single E (fun _ : Fin n ↦ Fin r → E) k u ∈ mcReducedSubspace g μ ↔
      (g k : Matrix (Fin r) (Fin r) E).mulVec u = u := by
  constructor
  · intro hmem
    rw [mcReducedSubspace_eq_sup, Submodule.mem_sup] at hmem
    obtain ⟨y, hyK, z, hzL, hyz⟩ := hmem
    obtain ⟨w, hw_eig, rfl⟩ := (mem_mcInftySubspace_iff_exists g hμ hn z).mp hzL
    have hfix_ne : ∀ j : Fin n, j ≠ k →
        (dropProd g j.1 : Matrix (Fin r) (Fin r) E).mulVec w =
          (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec w := by
      intro j hjk
      have h0 : y j + mcInftyEmbed g w j = 0 := by
        have := congrFun hyz j
        simpa [Pi.single_eq_of_ne hjk] using this
      have hzj : mcInftyEmbed g w j = -y j := eq_neg_of_add_eq_zero_right h0
      have hgz : (g j : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g w j) =
          mcInftyEmbed g w j := by
        rw [hzj, Matrix.mulVec_neg, hyK j]
      have hmul : (g j : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g w j) =
          (dropProd g j.1 : Matrix (Fin r) (Fin r) E).mulVec w := by
        rw [mcInftyEmbed_apply, Matrix.mulVec_mulVec]
        have h1 : (g j : Matrix (Fin r) (Fin r) E) *
            (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E) =
            (dropProd g j.1 : Matrix (Fin r) (Fin r) E) :=
          congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
            (dropProd_eq_mul_succ g j).symm
        rw [h1]
      rw [← hmul, hgz, mcInftyEmbed_apply]
    have hge_k : ∀ d : ℕ, d ≤ n → k.1 < d →
        (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec w = w := by
      intro d hd hkd
      induction hd_rem : n - d generalizing d with
      | zero =>
        have hdn : d = n := by omega
        subst hdn; rw [dropProd_of_ge g le_rfl]; simp
      | succ t ih =>
        have hd_lt : d < n := by omega
        have hne : (⟨d, hd_lt⟩ : Fin n) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [hfix_ne ⟨d, hd_lt⟩ hne]
        exact ih (d + 1) (by omega) (by omega) (by omega)
    have hle_k : ∀ d : ℕ, d ≤ k.1 →
        (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec w = ((μ⁻¹ : Eˣ) : E) • w := by
      intro d hdk
      induction d with
      | zero =>
        rw [dropProd_zero]
        have h1 := congrArg (((μ⁻¹ : Eˣ) : E) • ·) hw_eig
        simpa [smul_smul, Units.inv_mul] using h1
      | succ d ih =>
        have hd_lt : d < n := by omega
        have hne : (⟨d, hd_lt⟩ : Fin n) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [← hfix_ne ⟨d, hd_lt⟩ hne]
        exact ih (by omega)
    have hw_eig_all : ∀ j : Fin n,
        (g j : Matrix (Fin r) (Fin r) E).mulVec w =
          (if j = k then ((μ⁻¹ : Eˣ) : E) else 1) • w := by
      intro j
      have hmul_j :
          (g j : Matrix (Fin r) (Fin r) E).mulVec
            ((dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec w) =
          (dropProd g j.1 : Matrix (Fin r) (Fin r) E).mulVec w := by
        rw [Matrix.mulVec_mulVec]
        have h1 : (g j : Matrix (Fin r) (Fin r) E) *
            (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E) =
            (dropProd g j.1 : Matrix (Fin r) (Fin r) E) :=
          congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
            (dropProd_eq_mul_succ g j).symm
        rw [h1]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have h1 := hge_k (j.1 + 1) (by omega) (by omega)
        have h2 := hle_k j.1 le_rfl
        conv_lhs => rw [← h1]
        rw [hmul_j, h2]
      · simp only [hjk, ↓reduceIte, one_smul]
        by_cases hlt : k.1 < j.1
        · have h1 := hge_k (j.1 + 1) (by omega) (by omega)
          have h2 := hge_k j.1 (le_of_lt j.2) hlt
          conv_lhs => rw [← h1]
          rw [hmul_j, h2]
        · have hjl : j.1 + 1 ≤ k.1 := by
            have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
            omega
          have h1 := hle_k (j.1 + 1) hjl
          have h2 := hle_k j.1 (by omega)
          rw [h1, Matrix.mulVec_smul] at hmul_j
          rw [h2] at hmul_j
          have h3 := congrArg ((μ : E) • ·) hmul_j
          simpa [smul_smul, Units.mul_inv] using h3
    have hw0 : w = 0 := eq_zero_of_all_smul_of_irreducible hirr hr hw_eig_all
    subst hw0
    have hyu : y k = u := by
      have := congrFun hyz k
      simpa [mcInftyEmbed_apply] using this
    rw [← hyu]
    exact hyK k
  · intro hu
    apply Submodule.mem_sup_left
    intro j
    by_cases hjk : j = k
    · subst hjk; simpa using hu
    · simp [Pi.single_eq_of_ne hjk]

/-- **Range-Restriction Conjugacy at Finite Puncture `k < n`**: for irreducible `g` of rank
`2 ≤ r`, `μ ≠ 1`, `1 ≤ n`, `mcQuotientEnd g μ k` restricted to `range(G'_k - 1)` is conjugate to
`μ • g_k` restricted to `range(μ • g_k - μ • 1)`. -/
theorem mcQuotient_range_sub_one_conj {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r)
    {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n) (k : Fin n) :
    EndConjugate
      ((mcQuotientEnd g μ k).restrict (mapsTo_range_sub_smul (mcQuotientEnd g μ k) 1))
      ((((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin').restrict
        (mapsTo_range_sub_smul ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin') (μ : E)))) := by
  let e_k : (Fin r → E) →ₗ[E] (Fin n → Fin r → E) :=
    LinearMap.single E (fun _ : Fin n ↦ Fin r → E) k
  let mkQ := (mcReducedSubspace g μ).mkQ
  let φ : (Fin r → E) →ₗ[E] ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) := mkQ.comp e_k
  have hsingle_self : ∀ u : Fin r → E,
      mcConvEnd g μ k (e_k u) = e_k ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec u) := by
    intro u; ext i p
    by_cases hik : i = k
    · subst hik
      simp only [mcConvEnd_apply, ↓reduceIte, e_k, LinearMap.single_apply, Pi.single_eq_same]
      have h1 :
          ∑ x ∈ univ.filter (· < i),
            (μ : E) • ((g x : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single i u : Fin n → Fin r → E) x) -
              (Pi.single i u : Fin n → Fin r → E) x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxi : x ≠ i := ne_of_lt (mem_filter.mp hx).2
          simp [Pi.single_eq_of_ne hxi]
      have h2 :
          ∑ x ∈ univ.filter (i < ·),
            ((g x : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single i u : Fin n → Fin r → E) x) -
              (Pi.single i u : Fin n → Fin r → E) x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxi : x ≠ i := ne_of_gt (mem_filter.mp hx).2
          simp [Pi.single_eq_of_ne hxi]
      rw [h1, h2, add_zero, add_zero]
    · simp [mcConvEnd_apply, e_k, hik]
  have hcomm : φ.comp ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin') =
      (mcQuotientEnd g μ k).comp φ := by
    apply LinearMap.ext
    intro u
    simp only [φ, LinearMap.comp_apply, LinearMap.smul_apply, Matrix.toLin'_apply, mkQ,
      Submodule.mkQ_apply, mcQuotientEnd_mk, hsingle_self]
  have hrange_G : LinearMap.range (mcConvEnd g μ k - 1) = LinearMap.range e_k := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨(mcConvEnd g μ k v - v) k, ?_⟩
      ext i p
      by_cases hik : i = k
      · subst hik; simp [e_k]
      · simp [mcConvEnd_apply, e_k, hik]
    · -- Show `S_k := range(μ g_k - 1) ⊔ ⨆_{j ≠ k} range(g_j - 1) = ⊤`
      let Sk : Submodule E (Fin r → E) :=
        LinearMap.range ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin' - 1) ⊔
          ⨆ (j : Fin n) (_ : j ≠ k),
            LinearMap.range ((g j : Matrix (Fin r) (Fin r) E).toLin' - 1)
      have hSk_inv : ∀ j : Fin n, ∀ x ∈ Sk,
          (g j : Matrix (Fin r) (Fin r) E).mulVec x ∈ Sk := by
        intro j x hx
        by_cases hjk : j = k
        · subst hjk
          have hmem : (μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec x - x ∈ Sk :=
            Submodule.mem_sup_left ⟨x, by simp [Matrix.toLin'_apply]⟩
          have hμg : (μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec x ∈ Sk := by
            have : (μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec x =
                x + ((μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec x - x) := by abel
            rw [this]; exact Submodule.add_mem _ hx hmem
          have hsc := Submodule.smul_mem Sk ((μ⁻¹ : Eˣ) : E) hμg
          simpa [smul_smul, Units.inv_mul] using hsc
        · have hmem : (g j : Matrix (Fin r) (Fin r) E).mulVec x - x ∈ Sk :=
            Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
              (Submodule.mem_iSup_of_mem hjk ⟨x, by simp [Matrix.toLin'_apply]⟩))
          have : (g j : Matrix (Fin r) (Fin r) E).mulVec x =
              x + ((g j : Matrix (Fin r) (Fin r) E).mulVec x - x) := by abel
          rw [this]; exact Submodule.add_mem _ hx hmem
      have hSk_top : Sk = ⊤ := by
        rcases hirr.2 Sk hSk_inv with hbot | htop
        · exfalso
          have h1 : ∀ u : Fin r → E, (μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec u = u := by
            intro u
            have hm : (μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec u - u ∈
                (⊥ : Submodule E (Fin r → E)) :=
              hbot ▸ Submodule.mem_sup_left ⟨u, by simp [Matrix.toLin'_apply]⟩
            exact sub_eq_zero.mp ((Submodule.mem_bot E).mp hm)
          have h2 : ∀ j : Fin n, j ≠ k → ∀ u : Fin r → E,
              (g j : Matrix (Fin r) (Fin r) E).mulVec u = u := by
            intro j hjk u
            have hm : (g j : Matrix (Fin r) (Fin r) E).mulVec u - u ∈
                (⊥ : Submodule E (Fin r → E)) :=
              hbot ▸ Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
                (Submodule.mem_iSup_of_mem hjk ⟨u, by simp [Matrix.toLin'_apply]⟩))
            exact sub_eq_zero.mp ((Submodule.mem_bot E).mp hm)
          let e0 : Fin r → E := Pi.single ⟨0, by omega⟩ 1
          have he0_ne : e0 ≠ 0 := by
            intro h; have := congrFun h ⟨0, by omega⟩; simp [e0] at this
          have h0 : e0 = 0 := eq_zero_of_all_smul_of_irreducible hirr hr
            (c := fun j ↦ if j = k then ((μ⁻¹ : Eˣ) : E) else 1) (fun j ↦ by
              split_ifs with hjk
              · subst hjk
                have := congrArg (((μ⁻¹ : Eˣ) : E) • ·) (h1 e0)
                simpa [smul_smul, Units.inv_mul] using this
              · simpa [one_smul] using h2 j hjk e0)
          exact he0_ne h0
        · exact htop
      rintro _ ⟨u, rfl⟩
      have hu : u ∈ Sk := hSk_top.symm ▸ Submodule.mem_top
      have hmem_range : ∀ w ∈ Sk, e_k w ∈ LinearMap.range (mcConvEnd g μ k - 1) := by
        intro w hw
        have hle : Sk ≤ (LinearMap.range (mcConvEnd g μ k - 1)).comap e_k := by
          rw [sup_le_iff]
          constructor
          · rintro _ ⟨x, rfl⟩
            refine ⟨e_k x, ?_⟩
            simp only [LinearMap.sub_apply, one_apply_eq_self, hsingle_self, ← map_sub]
            rfl
          · refine iSup_le fun j ↦ iSup_le fun hjk ↦ ?_
            rintro _ ⟨x, rfl⟩
            let c : E := if j < k then ((μ⁻¹ : Eˣ) : E) else 1
            refine ⟨LinearMap.single E (fun _ : Fin n ↦ Fin r → E) j (c • x), ?_⟩
            ext i p
            by_cases hik : i = k
            · subst hik
              simp only [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, mcConvEnd_apply,
                ↓reduceIte, LinearMap.single_apply,
                Pi.single_eq_of_ne (Ne.symm hjk), Matrix.mulVec_zero, smul_zero, zero_add,
                e_k, Pi.single_eq_same, Matrix.toLin'_apply]
              by_cases hlt : j < i
              · have h1 :
                    ∑ q ∈ univ.filter (· < i),
                      (μ : E) • ((g q : Matrix (Fin r) (Fin r) E).mulVec
                        ((Pi.single j (c • x) : Fin n → Fin r → E) q) -
                        (Pi.single j (c • x) : Fin n → Fin r → E) q) =
                    (g j : Matrix (Fin r) (Fin r) E).mulVec x - x := by
                  rw [Finset.sum_eq_single j]
                  · simp [c, hlt, Matrix.mulVec_smul, ← smul_sub, smul_smul]
                  · intro q _ hqj; simp [Pi.single_eq_of_ne hqj]
                  · intro hj; exact absurd (mem_filter.mpr ⟨mem_univ j, hlt⟩) hj
                have h2 :
                    ∑ q ∈ univ.filter (i < ·),
                      ((g q : Matrix (Fin r) (Fin r) E).mulVec
                        ((Pi.single j (c • x) : Fin n → Fin r → E) q) -
                        (Pi.single j (c • x) : Fin n → Fin r → E) q) = 0 :=
                  Finset.sum_eq_zero fun q hq ↦ by
                    have hqj : q ≠ j := ne_of_gt (lt_trans hlt (mem_filter.mp hq).2)
                    simp [Pi.single_eq_of_ne hqj]
                rw [h1, h2, add_zero]
                simp
              · have hij : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjk)
                have h1 :
                    ∑ q ∈ univ.filter (· < i),
                      (μ : E) • ((g q : Matrix (Fin r) (Fin r) E).mulVec
                        ((Pi.single j (c • x) : Fin n → Fin r → E) q) -
                        (Pi.single j (c • x) : Fin n → Fin r → E) q) = 0 :=
                  Finset.sum_eq_zero fun q hq ↦ by
                    have hqj : q ≠ j := ne_of_lt (lt_trans (mem_filter.mp hq).2 hij)
                    simp [Pi.single_eq_of_ne hqj]
                have h2 :
                    ∑ q ∈ univ.filter (i < ·),
                      ((g q : Matrix (Fin r) (Fin r) E).mulVec
                        ((Pi.single j (c • x) : Fin n → Fin r → E) q) -
                        (Pi.single j (c • x) : Fin n → Fin r → E) q) =
                    (g j : Matrix (Fin r) (Fin r) E).mulVec x - x := by
                  rw [Finset.sum_eq_single j]
                  · simp [c, hlt]
                  · intro q _ hqj; simp [Pi.single_eq_of_ne hqj]
                  · intro hj; exact absurd (mem_filter.mpr ⟨mem_univ j, hij⟩) hj
                rw [h1, h2, zero_add]
                simp
            · simp [mcConvEnd_apply, e_k, hik]
        exact hle hw
      exact hmem_range u hu
  have hrange : LinearMap.range φ = LinearMap.range (mcQuotientEnd g μ k - 1) := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      have hu : e_k u ∈ LinearMap.range (mcConvEnd g μ k - 1) :=
        hrange_G ▸ LinearMap.mem_range_self e_k u
      obtain ⟨v, hv⟩ := hu
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      simp only [LinearMap.sub_apply, one_apply_eq_self, mkQ, Submodule.mkQ_apply,
        mcQuotientEnd_mk, φ, LinearMap.comp_apply]
      rw [← Submodule.Quotient.mk_sub]
      exact congrArg (Submodule.Quotient.mk (p := mcReducedSubspace g μ)) hv
    · rintro ⟨q', rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      have hv : (mcConvEnd g μ k - 1) v ∈ LinearMap.range e_k :=
        hrange_G ▸ LinearMap.mem_range_self _ v
      obtain ⟨u, hu⟩ := hv
      refine ⟨u, ?_⟩
      simp only [φ, LinearMap.comp_apply, mkQ, Submodule.mkQ_apply, LinearMap.sub_apply,
        one_apply_eq_self, mcQuotientEnd_mk]
      rw [← Submodule.Quotient.mk_sub]
      exact congrArg (Submodule.Quotient.mk (p := mcReducedSubspace g μ)) hu
  have hker : LinearMap.ker φ =
      LinearMap.ker ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin' - (μ : E) • 1) := by
    ext u
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, mkQ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, e_k, single_mem_mcReduced_iff g hirr hr hμ hn k u,
      LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLin'_apply, one_apply_eq_self,
      sub_eq_zero, smul_right_inj μ.ne_zero]
  exact endConjugate_range_of_ker_eq φ hcomm (by simpa only [one_smul] using hrange) hker

/-- **Range-Restriction Conjugacy at Infinity**: for irreducible `g` of rank `2 ≤ r`, `μ ≠ 1`,
`1 ≤ n`, let `P' := (List.ofFn (mcQuotientEnd g μ)).prod`. Then `P'` restricted to
`range(P' - μ • 1)` is conjugate to `μ • P_g` restricted to `range(μ • P_g - 1)`. -/
theorem mcQuotient_range_prod_sub_mu_conj {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r)
    {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n) :
    EndConjugate
      (((List.ofFn (mcQuotientEnd g μ)).prod).restrict
        (mapsTo_range_sub_smul (List.ofFn (mcQuotientEnd g μ)).prod (μ : E)))
      (((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin').restrict
        (mapsTo_range_sub_smul
          ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin') 1)) := by
  let P : Module.End E (Fin n → Fin r → E) := (List.ofFn (mcConvEnd g μ)).prod
  let P' : Module.End E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :=
    (List.ofFn (mcQuotientEnd g μ)).prod
  let mkQ := (mcReducedSubspace g μ).mkQ
  have hP'_mk : ∀ v : Fin n → Fin r → E, P' (mkQ v) = mkQ (P v) := by
    have hgen : ∀ (m : ℕ) (f : Fin m → Module.End E (Fin n → Fin r → E))
        (hf : ∀ i, mcReducedSubspace g μ ≤ (mcReducedSubspace g μ).comap (f i))
        (v : Fin n → Fin r → E),
        (List.ofFn (fun i ↦ Submodule.mapQ _ _ (f i) (hf i))).prod (mkQ v) =
          mkQ ((List.ofFn f).prod v) := by
      intro m
      induction m with
      | zero => intro _ _ v; simp
      | succ m ih =>
        intro f hf v
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
          mul_apply_eq_comp, mul_apply_eq_comp, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) v]
        rfl
    exact hgen n (mcConvEnd g μ) (mcConvEnd_mapsTo_mcReduced g μ)
  let ψ : (Fin r → E) →ₗ[E] ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :=
    mkQ.comp (mcInftyEmbed g)
  have hcomm : ψ.comp ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin') =
      P'.comp ψ := by
    apply LinearMap.ext
    intro u
    simp only [ψ, LinearMap.comp_apply, LinearMap.smul_apply, Matrix.toLin'_apply, hP'_mk,
      P, mcProdEnd_mcInftyEmbed]
  have hS_surj : Function.Surjective (mcSumMap g) := by
    rw [← LinearMap.range_eq_top]
    let R := LinearMap.range (mcSumMap g)
    have hR_inv : ∀ j : Fin n, ∀ x ∈ R, (g j : Matrix (Fin r) (Fin r) E).mulVec x ∈ R := by
      intro j x hx
      have hdiff : (g j : Matrix (Fin r) (Fin r) E).mulVec x - x ∈ R := by
        refine ⟨LinearMap.single E (fun _ : Fin n ↦ Fin r → E) j x, ?_⟩
        simp only [mcSumMap_apply, LinearMap.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact absurd (mem_univ _) h
      have : (g j : Matrix (Fin r) (Fin r) E).mulVec x =
          x + ((g j : Matrix (Fin r) (Fin r) E).mulVec x - x) := by abel
      rw [this]; exact Submodule.add_mem _ hx hdiff
    rcases hirr.2 R hR_inv with hbot | htop
    · exfalso
      let e0 : Fin r → E := Pi.single ⟨0, by omega⟩ 1
      have he0_ne : e0 ≠ 0 := by
        intro h; have := congrFun h ⟨0, by omega⟩; simp [e0] at this
      have h0 : e0 = 0 := eq_zero_of_all_smul_of_irreducible hirr hr (c := fun _ ↦ 1) (fun j ↦ by
        have hm : (g j : Matrix (Fin r) (Fin r) E).mulVec e0 - e0 ∈
            (⊥ : Submodule E (Fin r → E)) := by
          rw [← hbot]
          refine ⟨LinearMap.single E (fun _ : Fin n ↦ Fin r → E) j e0, ?_⟩
          simp only [mcSumMap_apply, LinearMap.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro h; exact absurd (mem_univ _) h
        simpa [one_smul, sub_eq_zero] using (Submodule.mem_bot E).mp hm)
      exact he0_ne h0
    · exact htop
  have hrange : LinearMap.range ψ = LinearMap.range (P' - (μ : E) • 1) := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hS_surj (((μ⁻¹ : Eˣ) : E) • u)
      refine ⟨mkQ v, ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hP'_mk,
        ← map_smul, ← map_sub, ψ, LinearMap.comp_apply]
      congr 1
      rw [mcProdEnd_sub_smul, hv, smul_smul, Units.mul_inv, one_smul]
    · rintro ⟨q', rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      refine ⟨(μ : E) • mcSumMap g v, ?_⟩
      change ψ ((μ : E) • mcSumMap g v) = P' (mkQ v) - (μ : E) • mkQ v
      rw [hP'_mk, ← LinearMap.map_smul mkQ, ← LinearMap.map_sub mkQ, mcProdEnd_sub_smul]
      rfl
  have hker : LinearMap.ker ψ =
      LinearMap.ker ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) := by
    ext u
    simp only [LinearMap.mem_ker, ψ, LinearMap.comp_apply, mkQ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLin'_apply, one_apply_eq_self, sub_eq_zero]
    constructor
    · intro hmem
      rw [mcReducedSubspace_eq_sup, Submodule.mem_sup] at hmem
      obtain ⟨y, hyK, z, hzL, hyz⟩ := hmem
      obtain ⟨w, hw_eig, rfl⟩ := (mem_mcInftySubspace_iff_exists g hμ hn z).mp hzL
      let u' := u - w
      have hy_eq : y = mcInftyEmbed g u' := by
        have : y = mcInftyEmbed g u - mcInftyEmbed g w := eq_sub_of_add_eq hyz
        rw [this, ← map_sub]
      have hdrop_eq : ∀ d : ℕ, d ≤ n →
          (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec u' = u' := by
        intro d hd
        induction hd_rem : n - d generalizing d with
        | zero =>
          have hdn : d = n := by omega
          subst hdn; rw [dropProd_of_ge g le_rfl]; simp
        | succ t ih =>
          have hd_lt : d < n := by omega
          let jd : Fin n := ⟨d, hd_lt⟩
          have hgj : (g jd : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u' jd) =
              mcInftyEmbed g u' jd := hy_eq ▸ hyK jd
          have hmul : (g jd : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u' jd) =
              (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec u' := by
            rw [mcInftyEmbed_apply, Matrix.mulVec_mulVec]
            have h1 : (g jd : Matrix (Fin r) (Fin r) E) *
                (dropProd g (d + 1) : Matrix (Fin r) (Fin r) E) =
                (dropProd g d : Matrix (Fin r) (Fin r) E) :=
              congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
                (dropProd_eq_mul_succ g jd).symm
            rw [h1]
          rw [← hmul, hgj, mcInftyEmbed_apply]
          exact ih (d + 1) (by omega) (by omega)
      have hu'_eig : ∀ j : Fin n,
          (g j : Matrix (Fin r) (Fin r) E).mulVec u' = (1 : E) • u' := by
        intro j
        rw [one_smul]
        conv_lhs => rw [← hdrop_eq (j.1 + 1) (by omega)]
        rw [Matrix.mulVec_mulVec]
        have h1 : (g j : Matrix (Fin r) (Fin r) E) *
            (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E) =
            (dropProd g j.1 : Matrix (Fin r) (Fin r) E) :=
          congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
            (dropProd_eq_mul_succ g j).symm
        rw [h1, hdrop_eq j.1 (le_of_lt j.2)]
      have hu'0 : u' = 0 := eq_zero_of_all_smul_of_irreducible hirr hr hu'_eig
      have huw : u = w := sub_eq_zero.mp hu'0
      rw [huw]; exact hw_eig
    · intro hu
      exact Submodule.mem_sup_right ((mem_mcInftySubspace_iff_exists g hμ hn _).mpr ⟨u, hu, rfl⟩)
  exact endConjugate_range_of_ker_eq ψ hcomm hrange (by simpa only [one_smul] using hker)

/-! ### 2. Exact Inversion Equivalence $\mathrm{MC}_{\mu^{-1}}(\mathrm{MC}_\mu(g)) \simeq g$ -/

/-- **Middle Convolution Inversion Equivalence** (Dettweiler–Reiter 2000, Theorem 2.6 & Lemma 2.9):
if `g : Fin n → GL (Fin r) E` is irreducible of rank `2 ≤ r`, `μ ≠ 1`, `1 ≤ n`, and
`Φ : ((Fin n → E^r) ⧸ (K ⊔ L)) ≃ₗ[E] E^{r'}` intertwines `mcQuotientEnd g μ k` with `g' k` where
`g' : Fin n → GL (Fin r') E` is irreducible (`1 ≤ r'`), then there exists an $E$-linear equivalence
`Ψ : ((Fin n → E^{r'}) ⧸ mcReducedSubspace g' μ⁻¹) ≃ₗ[E] (Fin r → E)` intertwining
`mcQuotientEnd g' μ⁻¹ k` with `g k` for every `k : Fin n`. -/
theorem mc_inversion_equiv {E : Type*} [Field E] {n r r' : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r)
    {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n)
    (g' : Fin n → GL (Fin r') E) (hirr' : IsIrreducibleGLTuple g')
    (Φ : ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) ≃ₗ[E] (Fin r' → E))
    (hΦ : ∀ k : Fin n, ∀ q,
      Φ (mcQuotientEnd g μ k q) = (g' k : Matrix (Fin r') (Fin r') E).mulVec (Φ q)) :
    ∃ Ψ : ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g' μ⁻¹) ≃ₗ[E] (Fin r → E),
      ∀ k : Fin n, ∀ q,
        Ψ (mcQuotientEnd g' μ⁻¹ k q) = (g k : Matrix (Fin r) (Fin r) E).mulVec (Ψ q) := by
  let e_s : Fin n → (Fin r → E) →ₗ[E] (Fin n → Fin r → E) :=
    fun k ↦ LinearMap.single E (fun _ : Fin n ↦ Fin r → E) k
  let β_raw : Fin n → (Fin n → Fin r → E) →ₗ[E] (Fin r → E) := fun k ↦
    ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1).comp
      ((LinearMap.proj k).comp (mcConvEnd g μ k - 1))
  have hβ_vanish : ∀ k : Fin n, mcReducedSubspace g μ ≤ LinearMap.ker (β_raw k) := by
    intro k
    rw [mcReducedSubspace_eq_sup, sup_le_iff]
    constructor
    · intro v hv
      rw [LinearMap.mem_ker]
      simp only [β_raw, LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self,
        LinearMap.proj_apply, Matrix.toLin'_apply]
      have hsub : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j = 0 :=
        fun j ↦ sub_eq_zero.mpr (hv j)
      have hGk : (mcConvEnd g μ k v - v) k = ((μ : E) - 1) • v k := by
        simp only [Pi.sub_apply, mcConvEnd_apply, ↓reduceIte,
          hv k, hsub, smul_zero, sum_const_zero, add_zero, sub_smul, one_smul]
      rw [hGk, Matrix.mulVec_smul, hv k, sub_self]
    · intro v hv
      rw [LinearMap.mem_ker]
      have hfix : mcConvEnd g μ k v = v := mem_mcInftySubspace_iff.mp hv k
      simp [β_raw, hfix]
  let β_bar : Fin n → (Fin r' → E) →ₗ[E] (Fin r → E) := fun k ↦
    ((mcReducedSubspace g μ).liftQ (β_raw k) (hβ_vanish k)).comp Φ.symm.toLinearMap
  have hβ_apply : ∀ (k : Fin n) (v : Fin n → Fin r → E),
      β_bar k (Φ (Submodule.Quotient.mk v)) =
        (g k : Matrix (Fin r) (Fin r) E).mulVec ((mcConvEnd g μ k v - v) k) -
          (mcConvEnd g μ k v - v) k := by
    intro k v
    simp [β_bar, β_raw, Matrix.toLin'_apply]
  -- Key equivariance identities for `β_bar`
  have hβ_same : ∀ (m : Fin n) (x : Fin r' → E),
      β_bar m ((g' m : Matrix (Fin r') (Fin r') E).mulVec x) =
        (μ : E) • (g m : Matrix (Fin r) (Fin r) E).mulVec (β_bar m x) := by
    intro m x
    obtain ⟨q, rfl⟩ := Φ.surjective x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← hΦ m, mcQuotientEnd_mk, hβ_apply, hβ_apply]
    let z : Fin r → E := (mcConvEnd g μ m v - v) m
    have hGm_v : mcConvEnd g μ m v = v + e_s m z := by
      ext i p
      by_cases him : i = m
      · subst him; simp [e_s, z]
      · simp [mcConvEnd_apply, e_s, him]
    have hsingle_m : (mcConvEnd g μ m (e_s m z) - e_s m z) m =
        (μ : E) • (g m : Matrix (Fin r) (Fin r) E).mulVec z - z := by
      simp only [Pi.sub_apply, mcConvEnd_apply, ↓reduceIte,
        e_s, LinearMap.single_apply, Pi.single_eq_same]
      have h1 :
          ∑ q ∈ univ.filter (· < m),
            (μ : E) • ((g q : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single m z : Fin n → Fin r → E) q) -
              (Pi.single m z : Fin n → Fin r → E) q) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hqm : q ≠ m := ne_of_lt (mem_filter.mp hq).2
          simp [Pi.single_eq_of_ne hqm]
      have h2 :
          ∑ q ∈ univ.filter (m < ·),
            ((g q : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single m z : Fin n → Fin r → E) q) -
              (Pi.single m z : Fin n → Fin r → E) q) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have hqm : q ≠ m := ne_of_gt (mem_filter.mp hq).2
          simp [Pi.single_eq_of_ne hqm]
      rw [h1, h2, add_zero, add_zero]
    have hstep : (mcConvEnd g μ m (mcConvEnd g μ m v) - mcConvEnd g μ m v) m =
        (μ : E) • (g m : Matrix (Fin r) (Fin r) E).mulVec z := by
      conv_lhs => rw [hGm_v]
      simp only [map_add, Pi.add_apply, Pi.sub_apply]
      have hre : (mcConvEnd g μ m v m + mcConvEnd g μ m (e_s m z) m) -
          (v m + e_s m z m) =
          (mcConvEnd g μ m v - v) m + (mcConvEnd g μ m (e_s m z) - e_s m z) m := by
        simp only [Pi.sub_apply]; abel
      rw [hre, hsingle_m]
      change z + ((μ : E) • (g m : Matrix (Fin r) (Fin r) E).mulVec z - z) = _
      abel
    rw [hstep, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_sub]
  have hβ_other : ∀ (m k : Fin n) (hkm : k ≠ m) (x : Fin r' → E),
      β_bar m ((g' k : Matrix (Fin r') (Fin r') E).mulVec x - x) =
        (if k < m then (μ : E) else 1) •
          ((g m : Matrix (Fin r) (Fin r) E).mulVec (β_bar k x) - β_bar k x) := by
    intro m k hkm x
    obtain ⟨q, rfl⟩ := Φ.surjective x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hsub : (g' k : Matrix (Fin r') (Fin r') E).mulVec (Φ (Submodule.Quotient.mk v)) -
        Φ (Submodule.Quotient.mk v) =
        Φ (Submodule.Quotient.mk (mcConvEnd g μ k v - v)) := by
      rw [← hΦ k, mcQuotientEnd_mk, ← map_sub, Submodule.Quotient.mk_sub]
    rw [hsub, hβ_apply, hβ_apply]
    let zk : Fin r → E := (mcConvEnd g μ k v - v) k
    have hdiff_k : mcConvEnd g μ k v - v = e_s k zk := by
      ext i p
      by_cases hik : i = k
      · subst hik; simp [e_s, zk]
      · simp [mcConvEnd_apply, e_s, hik]
    have hGm_single : (mcConvEnd g μ m (e_s k zk) - e_s k zk) m =
        (if k < m then (μ : E) else 1) •
          ((g k : Matrix (Fin r) (Fin r) E).mulVec zk - zk) := by
      simp only [Pi.sub_apply, mcConvEnd_apply, ↓reduceIte,
        e_s, LinearMap.single_apply, Pi.single_eq_of_ne hkm.symm, Matrix.mulVec_zero, smul_zero,
        zero_add, sub_zero]
      split_ifs with hlt
      · have h1 :
            ∑ q ∈ univ.filter (· < m),
              (μ : E) • ((g q : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k zk : Fin n → Fin r → E) q) -
                (Pi.single k zk : Fin n → Fin r → E) q) =
            (μ : E) • ((g k : Matrix (Fin r) (Fin r) E).mulVec zk - zk) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
          · intro hk; exact absurd (mem_filter.mpr ⟨mem_univ k, hlt⟩) hk
        have h2 :
            ∑ q ∈ univ.filter (m < ·),
              ((g q : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k zk : Fin n → Fin r → E) q) -
                (Pi.single k zk : Fin n → Fin r → E) q) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            have hqk : q ≠ k := ne_of_gt (lt_trans hlt (mem_filter.mp hq).2)
            simp [Pi.single_eq_of_ne hqk]
        rw [h1, h2, add_zero]
      · have hmk : m < k := lt_of_le_of_ne (not_lt.mp hlt) hkm.symm
        have h1 :
            ∑ q ∈ univ.filter (· < m),
              (μ : E) • ((g q : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k zk : Fin n → Fin r → E) q) -
                (Pi.single k zk : Fin n → Fin r → E) q) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            have hqk : q ≠ k := ne_of_lt (lt_trans (mem_filter.mp hq).2 hmk)
            simp [Pi.single_eq_of_ne hqk]
        have h2 :
            ∑ q ∈ univ.filter (m < ·),
              ((g q : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k zk : Fin n → Fin r → E) q) -
                (Pi.single k zk : Fin n → Fin r → E) q) =
            (g k : Matrix (Fin r) (Fin r) E).mulVec zk - zk := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro q _ hqk; simp [Pi.single_eq_of_ne hqk]
          · intro hk; exact absurd (mem_filter.mpr ⟨mem_univ k, hmk⟩) hk
        rw [h1, h2, zero_add, one_smul]
    conv_lhs => rw [hdiff_k, hGm_single]
    rw [Matrix.mulVec_smul, ← smul_sub]
  -- Define `Ψ_raw : (Fin n → E^{r'}) →ₗ[E] E^r`
  let Ψ_raw : (Fin n → Fin r' → E) →ₗ[E] (Fin r → E) :=
    ∑ k : Fin n, (β_bar k).comp (LinearMap.proj k)
  have hΨ_apply : ∀ w : Fin n → Fin r' → E, Ψ_raw w = ∑ k : Fin n, β_bar k (w k) := fun w ↦ by
    simp [Ψ_raw]
  have hΨ_equiv : ∀ (m : Fin n) (w : Fin n → Fin r' → E),
      Ψ_raw (mcConvEnd g' μ⁻¹ m w) = (g m : Matrix (Fin r) (Fin r) E).mulVec (Ψ_raw w) := by
    intro m w
    have hdiff : Ψ_raw (mcConvEnd g' μ⁻¹ m w) - Ψ_raw w =
        β_bar m ((mcConvEnd g' μ⁻¹ m w) m - w m) := by
      rw [hΨ_apply, hΨ_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
      · rw [← map_sub]
      · intro k _ hkm; simp [mcConvEnd_apply, hkm]
      · intro h; exact absurd (mem_univ _) h
    have hcalc : β_bar m ((mcConvEnd g' μ⁻¹ m w) m - w m) =
        (g m : Matrix (Fin r) (Fin r) E).mulVec (Ψ_raw w) - Ψ_raw w := by
      have hcoord : (mcConvEnd g' μ⁻¹ m w) m - w m =
          (((μ⁻¹ : Eˣ) : E) • (g' m : Matrix (Fin r') (Fin r') E).mulVec (w m) - w m) +
            (∑ k ∈ univ.filter (· < m),
              ((μ⁻¹ : Eˣ) : E) • ((g' k : Matrix (Fin r') (Fin r') E).mulVec (w k) - w k)) +
            (∑ k ∈ univ.filter (m < ·),
              ((g' k : Matrix (Fin r') (Fin r') E).mulVec (w k) - w k)) := by
        simp only [mcConvEnd_apply, ↓reduceIte]; abel
      rw [hcoord, map_add, map_add, map_sub, map_smul, hβ_same m (w m), smul_smul, Units.inv_mul,
        one_smul, map_sum, map_sum]
      have hs1 :
          ∑ k ∈ univ.filter (· < m),
            β_bar m (((μ⁻¹ : Eˣ) : E) •
              ((g' k : Matrix (Fin r') (Fin r') E).mulVec (w k) - w k)) =
          ∑ k ∈ univ.filter (· < m),
            ((g m : Matrix (Fin r) (Fin r) E).mulVec (β_bar k (w k)) - β_bar k (w k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < m := (mem_filter.mp hk).2
        rw [map_smul, hβ_other m k (ne_of_lt hlt) (w k)]
        simp [hlt, smul_smul]
      have hs2 :
          ∑ k ∈ univ.filter (m < ·),
            β_bar m ((g' k : Matrix (Fin r') (Fin r') E).mulVec (w k) - w k) =
          ∑ k ∈ univ.filter (m < ·),
            ((g m : Matrix (Fin r) (Fin r) E).mulVec (β_bar k (w k)) - β_bar k (w k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hgt : m < k := (mem_filter.mp hk).2
        have hnotlt : ¬ k < m := not_lt.mpr (le_of_lt hgt)
        rw [hβ_other m k (ne_of_gt hgt) (w k)]
        simp [hnotlt]
      rw [hs1, hs2, hΨ_apply, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
      have hpart : (univ : Finset (Fin n)) =
          insert m (univ.filter (· < m) ∪ univ.filter (m < ·)) := by
        ext j
        simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
        rcases lt_trichotomy j m with h | rfl | h <;> tauto
      have hnotmem : m ∉ univ.filter (· < m) ∪ univ.filter (m < ·) := by simp
      have hdisj : Disjoint (univ.filter (· < m)) (univ.filter (m < ·)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      conv_rhs => rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      abel
    exact sub_left_inj.mp (hdiff.trans hcalc)
  -- Check `mcReducedSubspace g' μ⁻¹ ≤ ker Ψ_raw`
  have hΨ_vanish : mcReducedSubspace g' μ⁻¹ ≤ LinearMap.ker Ψ_raw := by
    rw [mcReducedSubspace_eq_sup, sup_le_iff]
    constructor
    · intro w hwK
      rw [LinearMap.mem_ker, hΨ_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      obtain ⟨q, hq⟩ := Φ.surjective (w k)
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← hq, hβ_apply]
      have hfix_q : mcQuotientEnd g μ k (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
        apply Φ.injective
        rw [hΦ k, hq, hwK k]
      have hdiff_mem : mcConvEnd g μ k v - v ∈ mcReducedSubspace g μ := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hfix_q
      have hsingle_eq : e_s k ((mcConvEnd g μ k v - v) k) = mcConvEnd g μ k v - v := by
        ext i p
        by_cases hik : i = k
        · subst hik; simp [e_s]
        · simp [mcConvEnd_apply, e_s, hik]
      have hgk_fix : (g k : Matrix (Fin r) (Fin r) E).mulVec ((mcConvEnd g μ k v - v) k) =
          (mcConvEnd g μ k v - v) k :=
        (single_mem_mcReduced_iff g hirr hr hμ hn k _).mp (hsingle_eq.symm ▸ hdiff_mem)
      exact sub_eq_zero.mpr hgk_fix
    · intro w hwL
      rw [LinearMap.mem_ker]
      have hfix : ∀ m : Fin n,
          (g m : Matrix (Fin r) (Fin r) E).mulVec (Ψ_raw w) = (1 : E) • Ψ_raw w := by
        intro m
        have hm : mcConvEnd g' μ⁻¹ m w = w := mem_mcInftySubspace_iff.mp hwL m
        rw [← hΨ_equiv m w, hm, one_smul]
      exact eq_zero_of_all_smul_of_irreducible hirr hr hfix
  -- Check `Ψ_raw` is surjective
  have hΨ_surj : Function.Surjective Ψ_raw := by
    rw [← LinearMap.range_eq_top]
    have hR_inv : ∀ m : Fin n, ∀ x ∈ LinearMap.range Ψ_raw,
        (g m : Matrix (Fin r) (Fin r) E).mulVec x ∈ LinearMap.range Ψ_raw := by
      rintro m _ ⟨w, rfl⟩
      exact ⟨mcConvEnd g' μ⁻¹ m w, hΨ_equiv m w⟩
    rcases hirr.2 (LinearMap.range Ψ_raw) hR_inv with hbot | htop
    · exfalso
      have hΨ0 : ∀ (k : Fin n) (x : Fin r' → E), β_bar k x = 0 := by
        intro k x
        have hmem : Ψ_raw (LinearMap.single E (fun _ : Fin n ↦ Fin r' → E) k x) ∈
            (⊥ : Submodule E (Fin r → E)) :=
          hbot ▸ LinearMap.mem_range_self _ _
        rw [Submodule.mem_bot, hΨ_apply] at hmem
        rw [Finset.sum_eq_single k] at hmem
        · simpa using hmem
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro h; exact absurd (mem_univ _) h
      -- Then every `v : Fin n → E^r` lies in `K ⊔ L`, contradicting `r' > 0`
      have hall : ∀ v : Fin n → Fin r → E, v ∈ mcReducedSubspace g μ := by
        intro v
        have hμ1 : (μ : E) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hμ (Units.ext h)
        let y : Fin n → Fin r → E := fun k ↦ ((μ : E) - 1)⁻¹ • ((mcConvEnd g μ k v - v) k)
        have hyK : y ∈ mcKernelSubspace g := by
          intro k
          have h0 := hΨ0 k (Φ (Submodule.Quotient.mk v))
          rw [hβ_apply, sub_eq_zero] at h0
          simp only [y, Matrix.mulVec_smul, h0]
        have hvyL : v - y ∈ mcInftySubspace g μ := by
          rw [mem_mcInftySubspace_iff]
          intro k
          rw [← sub_eq_zero, map_sub]
          have hGy : mcConvEnd g μ k y - y = mcConvEnd g μ k v - v := by
            ext i p
            by_cases hik : i = k
            · subst hik
              have hsub : ∀ j : Fin n,
                  (g j : Matrix (Fin r) (Fin r) E).mulVec (y j) - y j = 0 :=
                fun j ↦ sub_eq_zero.mpr (hyK j)
              have hGyi : mcConvEnd g μ i y i = (μ : E) • y i := by
                simp only [mcConvEnd_apply, ↓reduceIte,
                  hyK i, hsub, smul_zero, sum_const_zero, add_zero]
              rw [Pi.sub_apply, Pi.sub_apply, hGyi]
              simp only [y, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
              have hmul : (μ : E) * (((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p)) -
                  ((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p) =
                  ((μ : E) - 1) * ((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p) := by ring
              rw [hmul, mul_inv_cancel₀ hμ1, one_mul]
            · simp [mcConvEnd_apply, hik]
          have : mcConvEnd g μ k v - mcConvEnd g μ k y - (v - y) =
              (mcConvEnd g μ k v - v) - (mcConvEnd g μ k y - y) := by abel
          rw [this, hGy, sub_self]
        have hv_eq : v = y + (v - y) := by abel
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hyK) (Submodule.mem_sup_right hvyL)
      let e0 : Fin r' → E := Pi.single ⟨0, hirr'.1⟩ 1
      obtain ⟨q, hq⟩ := Φ.surjective e0
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hq0 : (Submodule.Quotient.mk v :
          (Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hall v)
      rw [hq0, map_zero] at hq
      have h10 := congrFun hq ⟨0, hirr'.1⟩
      simp [e0] at h10
    · exact htop
  -- Descend `Ψ_raw` to quotient and prove injectivity via `mcQuotient_irreducible_submodule`
  let Ψ_bar : ((Fin n → Fin r' → E) ⧸ mcReducedSubspace g' μ⁻¹) →ₗ[E] (Fin r → E) :=
    (mcReducedSubspace g' μ⁻¹).liftQ Ψ_raw hΨ_vanish
  have hΨ_bar_surj : Function.Surjective Ψ_bar := by
    intro y
    obtain ⟨w, rfl⟩ := hΨ_surj y
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  have hΨ_bar_inj : Function.Injective Ψ_bar := by
    rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ k : Fin n, ∀ w ∈ LinearMap.ker Ψ_raw,
        mcConvEnd g' μ⁻¹ k w ∈ LinearMap.ker Ψ_raw := by
      intro k w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hΨ_equiv k w, hw, Matrix.mulVec_zero]
    have hμinv : μ⁻¹ ≠ 1 := by intro h; exact hμ (inv_eq_one.mp h)
    rcases mcQuotient_irreducible_submodule g' hirr' hμinv (LinearMap.ker Ψ_raw) hΨ_vanish hker_inv
      with hEq | hTop
    · rw [Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker] at hq
      have hw : w ∈ LinearMap.ker Ψ_raw := hq
      rw [hEq] at hw
      exact (Submodule.Quotient.mk_eq_zero _).mpr hw
    · exfalso
      let e0 : Fin r → E := Pi.single ⟨0, hirr.1⟩ 1
      obtain ⟨w, hw⟩ := hΨ_surj e0
      have hw0 : Ψ_raw w = 0 := LinearMap.mem_ker.mp (hTop.symm ▸ Submodule.mem_top)
      rw [hw0] at hw
      have h10 := congrFun hw ⟨0, hirr.1⟩
      simp [e0] at h10
  refine ⟨LinearEquiv.ofBijective Ψ_bar ⟨hΨ_bar_inj, hΨ_bar_surj⟩, fun k q ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hΨ_equiv k w

end PaperLib.AlgebraicGeometry.PerverseSheaves
