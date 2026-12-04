module

public import PaperLib.RepresentationTheory.Character.KulshammerGraph.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Multi-Coset Conjugate Intersections, Character Positivity, and Stabilizer Base Size

This module develops the multi-coset representation-theoretic and permutation-base machinery
underlying the Fritzsche--Külshammer--Reiche diameter bound for Külshammer graphs. Given a
subgroup `H ≤ G` of a finite group `G` and `m + 2` conjugates of `H` intersecting trivially,
shifting by `(g (Fin.last (m + 1)))⁻¹` produces an `(m + 1)`-tuple of left cosets in `G ⧸ H` on
which `H` acts regularly. Decomposing the restricted multi-coset representation
`Res_H^G (Ind_H^G W₁ ⊗ k[(G ⧸ H)^m])` into the free `H`-orbit summand and its complement proves
that `⟨(Ind_H^G α) · χ_H^m, Ind_H^G β⟩_G` is a positive integer `(n : k)` with `n ≥ d_α d_β ≥ 1`
over any field `k` of characteristic zero.

We also establish the core-free subgroup base-size dichotomy (`b_H(G) = 1` vs `b_H(G) ≥ 2`), the
equality `b_{G_ω}(G) = b(G, Ω)` for faithful transitive group actions, the complete-graph and
diameter-one structure of `K_k(S₃, G_ω)` realizing sharpness `Diam + 1 = b(S₃, Fin 3) = 2`, and
the subsingleton (`|G| = 1`) counterexample demonstrating that `[Nontrivial G]` is strictly
necessary for `Diam(K_k(G, H)) + 1 ≤ b_H(G)`.

## Main declarations

* `PaperLib.Subgroup.shiftedCosetTuple`, `PaperLib.Subgroup.inf_iInf_conj_shifted_eq_bot_iff`,
  `PaperLib.Subgroup.isRegularTuple_shiftedCosetTuple_iff`,
  `PaperLib.Subgroup.natCard_orbit_shiftedCosetTuple_eq`: equivalence between trivial
  intersection of `m + 2` conjugates of `H` and `H`-regularity of the shifted `(m + 1)`-tuple of
  left cosets.
* `PaperLib.Subgroup.exists_nat_pairing_indClassFun_mul_pow_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.pairing_indClassFun_mul_pow_ne_zero_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.exists_nat_characterPairing_indFDRep_mul_pow`,
  `PaperLib.Subgroup.characterPairing_indFDRep_mul_pow_ne_zero_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.exists_pos_nat_characterPairing_indIrreducible_mul_pow`,
  `PaperLib.Subgroup.characterPairing_indIrreducible_mul_pow_ne_zero_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.pairing_indIrreducibleCharacter_mul_pow_ne_zero_of_iInf_conj_eq_bot`:
  multi-coset trivial-intersection character positivity over any characteristic-zero field,
  alongside the sharpness counterexample `PaperLib.Subgroup.top_zmod_two_pairing_mul_pow_eq_zero`.
* `PaperLib.Subgroup.baseSize_pos_of_normalCore_eq_bot`,
  `PaperLib.Subgroup.eq_bot_of_baseSize_le_one_of_normalCore_eq_bot`,
  `PaperLib.Subgroup.exists_iInf_conj_eq_bot_of_two_le_baseSize`: core-free subgroup base-size
  dichotomy.
* `PaperLib.MulAction.stabilizer_baseSize_eq`, `PaperLib.MulAction.stabilizer_regularOrbitCount_eq`:
  equality of subgroup and permutation base sizes and regular orbit counts for faithful transitive
  actions.
* `PaperLib.MulAction.stabilizer_perm_fin_three_two`,
  `PaperLib.MulAction.kulshammerGraph_stabilizer_perm_fin_three_eq_top`,
  `PaperLib.MulAction.diam_kulshammerGraph_stabilizer_perm_fin_three`,
  `PaperLib.Subgroup.subsingleton_diam_kulshammerGraph_succ_gt_baseSize`: `S₃` sharpness
  computation and `|G| = 1` nontriviality counterexample.
-/

public section

universe u v w w₁ w₂

namespace PaperLib

/-! ### Section 1: Shifted Coset Tuples and Trivial Conjugate Intersection -/

namespace Subgroup

section ShiftedCosetTuple

variable {G : Type v} [Group G]

/-- Given a subgroup `H ≤ G` and `g : Fin (m + 2) → G`, the shifted `(m + 1)`-tuple of left cosets
`j ↦ ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc) • H` in `G ⧸ H`. -/
def shiftedCosetTuple (H : _root_.Subgroup G) {m : ℕ} (g : Fin (m + 2) → G) :
    Fin (m + 1) → G ⧸ H :=
  fun j ↦ QuotientGroup.mk ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc)

theorem shiftedCosetTuple_def (H : _root_.Subgroup G) {m : ℕ} (g : Fin (m + 2) → G) :
    shiftedCosetTuple H g =
      fun j ↦ QuotientGroup.mk ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc) := by
  rfl

@[simp, grind =]
theorem shiftedCosetTuple_apply (H : _root_.Subgroup G) {m : ℕ} (g : Fin (m + 2) → G)
    (j : Fin (m + 1)) :
    shiftedCosetTuple H g j = QuotientGroup.mk ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc) := by
  rfl

/-- Conjugating `m + 2` conjugates `g j H (g j)⁻¹` by `(g (Fin.last (m + 1)))⁻¹` identifies their
trivial intersection with `H ⊓ ⨅ j : Fin (m + 1), x_j H x_j⁻¹ = ⊥` where
`x_j = (g (Fin.last (m + 1)))⁻¹ * g j.castSucc`. -/
theorem inf_iInf_conj_shifted_eq_bot_iff (H : _root_.Subgroup G) {m : ℕ} (g : Fin (m + 2) → G) :
    H ⊓ (⨅ j : Fin (m + 1),
        H.map (MulAut.conj ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc) : G →* G)) = ⊥ ↔
      ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥ := by
  set gl := g (Fin.last (m + 1))
  simp only [_root_.Subgroup.eq_bot_iff_forall, _root_.Subgroup.mem_inf, _root_.Subgroup.mem_iInf]
  have hshift (x : G) (j : Fin (m + 1)) :
      x ∈ H.map (MulAut.conj (gl⁻¹ * g j.castSucc) : G →* G) ↔
        gl * x * gl⁻¹ ∈ H.map (MulAut.conj (g j.castSucc) : G →* G) := by
    simp only [_root_.Subgroup.mem_map, MonoidHom.coe_ofClass, MulAut.conj_apply]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, ?_⟩⟩
    · rw [← hux]; group
    · calc (gl⁻¹ * g j.castSucc) * u * (gl⁻¹ * g j.castSucc)⁻¹
          = gl⁻¹ * (g j.castSucc * u * (g j.castSucc)⁻¹) * gl := by group
        _ = gl⁻¹ * (gl * x * gl⁻¹) * gl := by rw [hux]
        _ = x := by group
  have hlast (x : G) :
      x ∈ H ↔ gl * x * gl⁻¹ ∈ H.map (MulAut.conj gl : G →* G) := by
    simp only [_root_.Subgroup.mem_map, MonoidHom.coe_ofClass, MulAut.conj_apply]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hux⟩ ↦ ?_⟩
    have heq : u = x := (MulAut.conj gl).injective hux
    rwa [← heq]
  constructor
  · intro h y hy
    rw [Fin.forall_fin_succ'] at hy
    obtain ⟨u, hu, huy⟩ := _root_.Subgroup.mem_map.mp hy.2
    have huy' : gl * u * gl⁻¹ = y := huy
    have hu1 : u = 1 := h u ⟨hu, fun j ↦ (hshift u j).mpr (huy'.symm ▸ hy.1 j)⟩
    rw [← huy', hu1]; group
  · intro h x ⟨hxH, hxj⟩
    have hy1 : gl * x * gl⁻¹ = 1 :=
      h (gl * x * gl⁻¹) (Fin.forall_fin_succ'.mpr ⟨fun j ↦ (hshift x j).mp (hxj j),
        (hlast x).mp hxH⟩)
    exact (MulAut.conj gl).injective (by simpa [MulAut.conj_apply] using hy1)

/-- The shifted coset `(m + 1)`-tuple `shiftedCosetTuple H g` is `H`-regular if and only if the
`m + 2` conjugates `g j H (g j)⁻¹` have trivial intersection. -/
theorem isRegularTuple_shiftedCosetTuple_iff (H : _root_.Subgroup G) {m : ℕ}
    (g : Fin (m + 2) → G) :
    MulAction.IsRegularTuple H (shiftedCosetTuple H g) ↔
      ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥ := by
  rw [← inf_iInf_conj_shifted_eq_bot_iff H g,
    MulAction.isRegularTuple_iff_forall_smul_eq, _root_.Subgroup.eq_bot_iff_forall]
  have hfix (s : G) (j : Fin (m + 1)) :
      s • shiftedCosetTuple H g j = shiftedCosetTuple H g j ↔
        s ∈ H.map (MulAut.conj ((g (Fin.last (m + 1)))⁻¹ * g j.castSucc) : G →* G) := by
    let xj := (g (Fin.last (m + 1)))⁻¹ * g j.castSucc
    rw [shiftedCosetTuple_apply]
    change s • (QuotientGroup.mk xj : G ⧸ H) = QuotientGroup.mk xj ↔
      s ∈ H.map (MulAut.conj xj : G →* G)
    rw [_root_.MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    simp only [_root_.Subgroup.mem_map, MonoidHom.coe_ofClass, MulAut.conj_apply]
    refine ⟨fun hmem ↦ ⟨xj⁻¹ * s * xj, ?_, by group⟩, fun ⟨u, hu, hus⟩ ↦ ?_⟩
    · have heq : xj⁻¹ * s * xj = ((s * xj)⁻¹ * xj)⁻¹ := by group
      rw [heq]
      exact H.inv_mem hmem
    · rw [← hus]
      have hinv : (xj * u * xj⁻¹ * xj)⁻¹ * xj = u⁻¹ := by group
      rw [hinv]
      exact H.inv_mem hu
  constructor
  · intro hreg x hx
    rw [_root_.Subgroup.mem_inf, _root_.Subgroup.mem_iInf] at hx
    exact congrArg Subtype.val (hreg ⟨x, hx.1⟩ fun j ↦ (hfix x j).mpr (hx.2 j))
  · intro hbot s hs
    apply Subtype.ext
    refine hbot s.1 ?_
    rw [_root_.Subgroup.mem_inf, _root_.Subgroup.mem_iInf]
    exact ⟨s.2, fun j ↦ (hfix s.1 j).mp (hs j)⟩

/-- When `m + 2` conjugates `g j H (g j)⁻¹` of a subgroup `H` of a finite group `G` intersect
trivially, the `H`-orbit of `shiftedCosetTuple H g` in `Fin (m + 1) → G ⧸ H` has cardinality
`Nat.card H`. -/
theorem natCard_orbit_shiftedCosetTuple_eq [Finite G] (H : _root_.Subgroup G) {m : ℕ}
    {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    Nat.card (_root_.MulAction.orbit H (shiftedCosetTuple H g)) = Nat.card H :=
  (MulAction.isRegularPoint_iff_natCard_orbit_eq (shiftedCosetTuple H g)).mp <|
    (MulAction.isRegularPoint_def H _).mpr <|
      (MulAction.isRegularTuple_def H _).mp ((isRegularTuple_shiftedCosetTuple_iff H g).mpr hg)

end ShiftedCosetTuple

/-! ### Section 2: Multi-Coset Monomial Model and Character Positivity -/

section MultiCosetPairing

private noncomputable def leftCosetFactor {G : Type v} [Group G] (H : _root_.Subgroup G) (y : G) :
    H :=
  ⟨y * (QuotientGroup.mk y⁻¹ : G ⧸ H).out, by
    have hout : (QuotientGroup.mk (QuotientGroup.mk y⁻¹ : G ⧸ H).out : G ⧸ H) =
        QuotientGroup.mk y⁻¹ := QuotientGroup.out_eq' _
    have hmem : ((QuotientGroup.mk y⁻¹ : G ⧸ H).out)⁻¹ * y⁻¹ ∈ H := QuotientGroup.eq.mp hout
    simpa [mul_inv_rev] using H.inv_mem hmem⟩

private lemma coe_leftCosetFactor_mul_out_inv {G : Type v} [Group G] (H : _root_.Subgroup G)
    (y : G) :
    (leftCosetFactor H y : G) * ((QuotientGroup.mk y⁻¹ : G ⧸ H).out)⁻¹ = y := by
  change (y * (QuotientGroup.mk y⁻¹ : G ⧸ H).out) * ((QuotientGroup.mk y⁻¹ : G ⧸ H).out)⁻¹ = y
  group

private lemma mk_mul_inv_eq {G : Type v} [Group G] (H : _root_.Subgroup G) (s : H) (y : G) :
    (QuotientGroup.mk ((s : G) * y)⁻¹ : G ⧸ H) = QuotientGroup.mk y⁻¹ := by
  rw [QuotientGroup.eq]
  have h : ((s : G) * y)⁻¹⁻¹ * y⁻¹ = (s : G) := by group
  rw [h]
  exact s.2

private lemma leftCosetFactor_mul {G : Type v} [Group G] (H : _root_.Subgroup G) (s : H)
    (y : G) :
    leftCosetFactor H ((s : G) * y) = s * leftCosetFactor H y := by
  apply Subtype.ext
  change ((s : G) * y) * (QuotientGroup.mk ((s : G) * y)⁻¹ : G ⧸ H).out =
    (s : G) * (y * (QuotientGroup.mk y⁻¹ : G ⧸ H).out)
  rw [mk_mul_inv_eq H s y, mul_assoc]

private lemma leftCosetFactor_out_inv {G : Type v} [Group G] (H : _root_.Subgroup G)
    (q : G ⧸ H) :
    leftCosetFactor H q.out⁻¹ = 1 := by
  apply Subtype.ext
  have hq : (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H) = q := by
    rw [inv_inv, QuotientGroup.out_eq']
  change q.out⁻¹ * (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H).out = 1
  rw [hq, inv_mul_cancel]

private def multiCosetSubmodule {k : Type u} {G : Type v} {W : Type w} [Field k] [Group G]
    [AddCommGroup W] [Module k W] (H : _root_.Subgroup G) (ρ : Representation k H W) (m : ℕ) :
    Submodule k (G × (Fin m → G ⧸ H) → W) where
  carrier := {F | ∀ (s : H) (y : G) (c : Fin m → G ⧸ H), F ((s : G) * y, c) = ρ s (F (y, c))}
  zero_mem' s y c := by simp
  add_mem' h₁ h₂ s y c := by simp [h₁ s y c, h₂ s y c]
  smul_mem' r F hF s y c := by simp [hF s y c]

private def multiCosetCoindRep {k : Type u} {G : Type v} {W : Type w} [Field k] [Group G]
    [AddCommGroup W] [Module k W] (H : _root_.Subgroup G) (ρ : Representation k H W) (m : ℕ) :
    Representation k G (multiCosetSubmodule H ρ m) where
  toFun g :=
    { toFun := fun F ↦ ⟨fun yc ↦ F.1 (yc.1 * g, g⁻¹ • yc.2),
        fun s y c ↦ by
          dsimp only
          rw [mul_assoc, F.2 s (y * g) (g⁻¹ • c)]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext F ⟨y, c⟩
    change F.1 (y * 1, (1 : G)⁻¹ • c) = F.1 (y, c)
    simp
  map_mul' g₁ g₂ := by
    ext F ⟨y, c⟩
    change F.1 (y * (g₁ * g₂), (g₁ * g₂)⁻¹ • c) = F.1 ((y * g₁) * g₂, g₂⁻¹ • (g₁⁻¹ • c))
    rw [mul_assoc, mul_inv_rev, mul_smul]

private noncomputable def multiCosetLinearEquiv {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) (m : ℕ) :
    multiCosetSubmodule H ρ m ≃ₗ[k] ((Fin (m + 1) → G ⧸ H) → W) where
  toFun F p := F.1 ((p 0).out⁻¹, Fin.tail p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Φ :=
    ⟨fun yc ↦ ρ (leftCosetFactor H yc.1) (Φ (Fin.cons (QuotientGroup.mk yc.1⁻¹) yc.2)),
      fun s y c ↦ by
        dsimp only
        rw [mk_mul_inv_eq H s y, leftCosetFactor_mul H s y, map_mul, mul_apply_eq_comp]⟩
  left_inv F := by
    ext ⟨y, c⟩
    dsimp only
    rw [Fin.cons_zero, Fin.tail_cons, ← F.2 (leftCosetFactor H y) _ c,
      coe_leftCosetFactor_mul_out_inv]
  right_inv Φ := by
    funext p
    dsimp only
    have hq : (QuotientGroup.mk ((p 0).out⁻¹)⁻¹ : G ⧸ H) = p 0 := by
      rw [inv_inv, QuotientGroup.out_eq']
    rw [leftCosetFactor_out_inv H (p 0), hq, map_one, _root_.one_apply_eq_self, Fin.cons_self_tail]

private noncomputable def multiCosetRep {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) (m : ℕ) :
    Representation k G ((Fin (m + 1) → G ⧸ H) → W) where
  toFun g :=
    (multiCosetLinearEquiv H ρ m).toLinearMap ∘ₗ
      multiCosetCoindRep H ρ m g ∘ₗ (multiCosetLinearEquiv H ρ m).symm.toLinearMap
  map_one' := by
    ext Φ p
    simp
  map_mul' g₁ g₂ := by
    ext Φ p
    simp [map_mul]

private lemma multiCosetRep_apply {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) (m : ℕ) (x : G) (Φ : (Fin (m + 1) → G ⧸ H) → W)
    (p : Fin (m + 1) → G ⧸ H) :
    multiCosetRep H ρ m x Φ p =
      ρ (leftCosetFactor H ((p 0).out⁻¹ * x)) (Φ (x⁻¹ • p)) := by
  change ρ (leftCosetFactor H ((p 0).out⁻¹ * x))
      (Φ (Fin.cons (QuotientGroup.mk ((p 0).out⁻¹ * x)⁻¹) (x⁻¹ • Fin.tail p))) = _
  congr 2
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, mul_inv_rev, inv_inv]
    calc (QuotientGroup.mk (x⁻¹ * (p 0).out) : G ⧸ H)
        = x⁻¹ • QuotientGroup.mk (p 0).out := rfl
      _ = x⁻¹ • p 0 := by rw [QuotientGroup.out_eq']
  · rw [Fin.cons_succ]
    rfl

private lemma character_multiCosetRep {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [Finite G] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (H : _root_.Subgroup G) (ρ : Representation k H W) (m : ℕ) (x : G) :
    (multiCosetRep H ρ m).character x =
      H.indClassFun ρ.character x * H.indClassFun (1 : H → k) x ^ m := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let P := Fin (m + 1) → G ⧸ H
  rw [Representation.character, LinearMap.trace_pi]
  have hdiag (p : P) :
      LinearMap.trace k W
          (LinearMap.proj p ∘ₗ multiCosetRep H ρ m x ∘ₗ
            LinearMap.single k (fun _ : P ↦ W) p) =
        Function.indTerm ρ.character x (p 0).out *
          if x • Fin.tail p = Fin.tail p then (1 : k) else 0 := by
    by_cases hp : x • p = p
    · have hp_inv : x⁻¹ • p = p :=
        calc x⁻¹ • p = x⁻¹ • (x • p) := by rw [hp]
          _ = p := inv_smul_smul x p
      have hp0 : x • p 0 = p 0 := congrFun hp 0
      have htail : x • Fin.tail p = Fin.tail p := funext fun j ↦ congrFun hp j.succ
      have hp0_inv : (QuotientGroup.mk (((p 0).out⁻¹ * x)⁻¹) : G ⧸ H) = p 0 :=
        calc (QuotientGroup.mk (((p 0).out⁻¹ * x)⁻¹) : G ⧸ H)
            = x⁻¹ • QuotientGroup.mk (p 0).out := by rw [mul_inv_rev, inv_inv]; rfl
          _ = x⁻¹ • p 0 := by rw [QuotientGroup.out_eq']
          _ = x⁻¹ • (x • p 0) := by rw [hp0]
          _ = p 0 := inv_smul_smul x (p 0)
      have hmem : (p 0).out⁻¹ * x * (p 0).out ∈ H := by
        have h1 := (leftCosetFactor H ((p 0).out⁻¹ * x)).2
        change ((p 0).out⁻¹ * x) * (QuotientGroup.mk (((p 0).out⁻¹ * x)⁻¹) : G ⧸ H).out ∈ H at h1
        rwa [hp0_inv] at h1
      have hfac : leftCosetFactor H ((p 0).out⁻¹ * x) = ⟨(p 0).out⁻¹ * x * (p 0).out, hmem⟩ := by
        apply Subtype.ext
        change ((p 0).out⁻¹ * x) * (QuotientGroup.mk (((p 0).out⁻¹ * x)⁻¹) : G ⧸ H).out = _
        rw [hp0_inv]
      have hlin : LinearMap.proj p ∘ₗ multiCosetRep H ρ m x ∘ₗ
            LinearMap.single k (fun _ : P ↦ W) p =
          ρ ⟨(p 0).out⁻¹ * x * (p 0).out, hmem⟩ := by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
        rw [multiCosetRep_apply, hp_inv, hfac, Pi.single_eq_same]
      rw [hlin, ite_eq_left htail, mul_one, Function.indTerm_apply, dite_eq_left hmem,
        Representation.character]
    · have hp_inv : x⁻¹ • p ≠ p := fun h ↦ hp <|
        calc x • p = x • (x⁻¹ • p) := by rw [h]
          _ = p := smul_inv_smul x p
      have hlin : LinearMap.proj p ∘ₗ multiCosetRep H ρ m x ∘ₗ
            LinearMap.single k (fun _ : P ↦ W) p = 0 := by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
          LinearMap.zero_apply]
        rw [multiCosetRep_apply, Pi.single_eq_of_ne hp_inv, map_zero]
      rw [hlin, map_zero]
      by_cases htail : x • Fin.tail p = Fin.tail p
      · have hp0 : x • p 0 ≠ p 0 := fun hp0 ↦ hp <| funext fun i ↦
          Fin.cases hp0 (fun j ↦ congrFun htail j) i
        have hp0' : x • ((p 0).out : G ⧸ H) ≠ ((p 0).out : G ⧸ H) := by
          rwa [QuotientGroup.out_eq']
        rw [Function.indTerm_eq_zero_of_smul_mk_ne _ hp0', zero_mul]
      · rw [ite_eq_right htail, mul_zero]
  rw [Finset.sum_congr rfl fun p _ ↦ hdiag p]
  let eCons : (G ⧸ H) × (Fin m → G ⧸ H) ≃ P :=
    { toFun := fun qc ↦ Fin.cons qc.1 qc.2
      invFun := fun p ↦ (p 0, Fin.tail p)
      left_inv := fun qc ↦ Prod.ext (Fin.cons_zero (α := fun _ ↦ G ⧸ H) qc.1 qc.2)
        (Fin.tail_cons (α := fun _ ↦ G ⧸ H) qc.1 qc.2)
      right_inv := fun p ↦ Fin.cons_self_tail p }
  rw [← eCons.sum_comp, Fintype.sum_prod_type]
  simp only [eCons, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hind₁ : (∑ q : G ⧸ H, Function.indTerm ρ.character x q.out) =
      H.indClassFun ρ.character x := by
    rw [_root_.Subgroup.indClassFun_apply]
    have hfin : Fintype.ofFinite (G ⧸ H) = ‹Fintype (G ⧸ H)› := Subsingleton.elim _ _
    rw [hfin]
    exact Finset.sum_congr rfl fun q _ ↦ Function.indTerm_apply ρ.character x q.out
  have hind₂ : (∑ c : Fin m → G ⧸ H, if x • c = c then (1 : k) else 0) =
      H.indClassFun (1 : H → k) x ^ m := by
    have hprod_sum : (∑ c : Fin m → G ⧸ H, if x • c = c then (1 : k) else 0) =
        ∑ c : Fin m → G ⧸ H, ∏ i : Fin m, (if x • c i = c i then (1 : k) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : x • c = c
      · rw [ite_eq_left hc]
        symm
        refine Finset.prod_eq_one fun i _ ↦ ite_eq_left (congrFun hc i)
      · rw [ite_eq_right hc]
        have hex : ∃ i : Fin m, x • c i ≠ c i := by
          by_contra hall
          push Not at hall
          exact hc (funext hall)
        obtain ⟨i, hi⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hprod_sum,
      ← Fintype.prod_sum (fun (_ : Fin m) (q : G ⧸ H) ↦ if x • q = q then (1 : k) else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [_root_.Subgroup.indClassFun_apply]
    have hfin : Fintype.ofFinite (G ⧸ H) = ‹Fintype (G ⧸ H)› := Subsingleton.elim _ _
    rw [hfin]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hiff : x • q = q ↔ q.out⁻¹ * x * q.out ∈ H := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [_root_.MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      exact ⟨fun h ↦ by simpa [mul_assoc] using H.inv_mem h,
        fun h ↦ by simpa [mul_assoc] using H.inv_mem h⟩
    by_cases hq : q.out⁻¹ * x * q.out ∈ H
    · rw [ite_eq_left (hiff.mpr hq), dite_eq_left hq, Pi.one_apply]
    · rw [ite_eq_right (mt hiff.mp hq), dite_eq_right hq]
  rw [hind₁, hind₂]

private lemma inv_smul_mem_orbit_iff {G : Type v} [Group G] (H : _root_.Subgroup G) {m : ℕ}
    (p₀ p : Fin (m + 1) → G ⧸ H) (s : H) :
    (s : G)⁻¹ • p ∈ _root_.MulAction.orbit H p₀ ↔ p ∈ _root_.MulAction.orbit H p₀ := by
  change s⁻¹ • p ∈ _root_.MulAction.orbit H p₀ ↔ p ∈ _root_.MulAction.orbit H p₀
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨s * h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨s⁻¹ * h, ?_⟩⟩
  · dsimp only at hh ⊢
    rw [mul_smul, hh, smul_inv_smul]
  · dsimp only at hh ⊢
    rw [mul_smul, hh]

private noncomputable def orbitSubrep {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) {m : ℕ} (p₀ : Fin (m + 1) → G ⧸ H) :
    Subrepresentation ((multiCosetRep H ρ m).comp H.subtype) where
  toSubmodule :=
    { carrier := {Φ | ∀ p ∉ _root_.MulAction.orbit H p₀, Φ p = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun h₁ h₂ p hp ↦ by simp [h₁ p hp, h₂ p hp]
      smul_mem' := fun r Φ hΦ p hp ↦ by simp [hΦ p hp] }
  apply_mem_toSubmodule s Φ hΦ p hp := by
    change multiCosetRep H ρ m (s : G) Φ p = 0
    rw [multiCosetRep_apply, hΦ ((s : G)⁻¹ • p) (mt (inv_smul_mem_orbit_iff H p₀ p s).mp hp),
      map_zero]

private noncomputable def complOrbitSubrep {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) {m : ℕ} (p₀ : Fin (m + 1) → G ⧸ H) :
    Subrepresentation ((multiCosetRep H ρ m).comp H.subtype) where
  toSubmodule :=
    { carrier := {Φ | ∀ p ∈ _root_.MulAction.orbit H p₀, Φ p = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun h₁ h₂ p hp ↦ by simp [h₁ p hp, h₂ p hp]
      smul_mem' := fun r Φ hΦ p hp ↦ by simp [hΦ p hp] }
  apply_mem_toSubmodule s Φ hΦ p hp := by
    change multiCosetRep H ρ m (s : G) Φ p = 0
    rw [multiCosetRep_apply, hΦ ((s : G)⁻¹ • p) ((inv_smul_mem_orbit_iff H p₀ p s).mpr hp),
      map_zero]

private lemma isCompl_orbitSubrep {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [AddCommGroup W] [Module k W] (H : _root_.Subgroup G)
    (ρ : Representation k H W) {m : ℕ} (p₀ : Fin (m + 1) → G ⧸ H) :
    IsCompl (orbitSubrep H ρ p₀) (complOrbitSubrep H ρ p₀) := by
  classical
  rw [← Subrepresentation.isCompl_toSubmodule, isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · ext Φ
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ funext fun p ↦ ?_,
      fun h ↦ by subst h; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
    by_cases hp : p ∈ _root_.MulAction.orbit H p₀
    · exact h₂ p hp
    · exact h₁ p hp
  · rw [eq_top_iff]
    intro Φ _
    let Φ₁ : (Fin (m + 1) → G ⧸ H) → W :=
      fun p ↦ if p ∈ _root_.MulAction.orbit H p₀ then Φ p else 0
    let Φ₂ : (Fin (m + 1) → G ⧸ H) → W :=
      fun p ↦ if p ∈ _root_.MulAction.orbit H p₀ then 0 else Φ p
    have h₁ : Φ₁ ∈ (orbitSubrep H ρ p₀).toSubmodule := fun p hp ↦ ite_eq_right hp
    have h₂ : Φ₂ ∈ (complOrbitSubrep H ρ p₀).toSubmodule := fun p hp ↦ ite_eq_left hp
    have hsum : Φ₁ + Φ₂ = Φ := funext fun p ↦ by
      by_cases hp : p ∈ _root_.MulAction.orbit H p₀ <;> simp [Φ₁, Φ₂, hp]
    rw [← hsum]
    exact Submodule.add_mem_sup h₁ h₂

private lemma character_orbitSubrep_of_isRegularTuple {k : Type u} {G : Type v} {W : Type w}
    [Field k] [Group G] [Finite G] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (H : _root_.Subgroup G) [DecidableEq H] (ρ : Representation k H W) {m : ℕ}
    {p₀ : Fin (m + 1) → G ⧸ H} (hreg : MulAction.IsRegularTuple H p₀) (s : H) :
    (orbitSubrep H ρ p₀).toRepresentation.character s =
      if s = 1 then ((Nat.card H * Module.finrank k W : ℕ) : k) else 0 := by
  classical
  let O := _root_.MulAction.orbit H p₀
  let _ : Fintype O := Fintype.ofFinite O
  let eO : (orbitSubrep H ρ p₀).toSubmodule ≃ₗ[k] (O → W) :=
    { toFun := fun Φ q ↦ Φ.1 q.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun Ψ ↦ ⟨fun p ↦ if hp : p ∈ O then Ψ ⟨p, hp⟩ else 0,
        fun p hp ↦ dite_eq_right hp⟩
      left_inv := fun Φ ↦ Subtype.ext <| funext fun p ↦ by
        by_cases hp : p ∈ O
        · exact dite_eq_left hp
        · exact (dite_eq_right hp).trans (Φ.2 p hp).symm
      right_inv := fun Ψ ↦ funext fun q ↦ dite_eq_left q.2 }
  by_cases hs : s = 1
  · subst hs
    rw [ite_eq_left rfl, Representation.char_one]
    have hcardO : Fintype.card O = Nat.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact (MulAction.isRegularPoint_iff_natCard_orbit_eq p₀).mp <|
        (MulAction.isRegularPoint_def H p₀).mpr ((MulAction.isRegularTuple_def H p₀).mp hreg)
    rw [eO.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcardO,
      smul_eq_mul]
  · rw [ite_eq_right hs, Representation.character, ← LinearMap.trace_conj' _ eO, LinearMap.trace_pi]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : (⟨(s : G)⁻¹ • q.1, (inv_smul_mem_orbit_iff H p₀ q.1 s).mpr q.2⟩ : O) ≠ q := by
      intro heq
      have hsq : (s : G)⁻¹ • q.1 = q.1 := congrArg Subtype.val heq
      obtain ⟨h, hh⟩ := q.2
      dsimp only at hh
      have hfix : (h⁻¹ * s⁻¹ * h) • p₀ = p₀ := by
        calc (h⁻¹ * s⁻¹ * h) • p₀
            = h⁻¹ • ((s : G)⁻¹ • (h • p₀)) := by rw [mul_smul, mul_smul]; rfl
          _ = h⁻¹ • ((s : G)⁻¹ • q.1) := by rw [hh]
          _ = h⁻¹ • q.1 := by rw [hsq]
          _ = h⁻¹ • (h • p₀) := by rw [← hh]
          _ = p₀ := inv_smul_smul h p₀
      have hconj1 : h⁻¹ * s⁻¹ * h = 1 :=
        (MulAction.isRegularPoint_iff_smul_eq_self H p₀).mp
          ((MulAction.isRegularPoint_def H p₀).mpr ((MulAction.isRegularTuple_def H p₀).mp hreg))
          _ hfix
      have hs1 : s = 1 := by
        have hsinv : s⁻¹ = h * 1 * h⁻¹ := by rw [← hconj1]; group
        rw [mul_one, mul_inv_cancel] at hsinv
        exact inv_eq_one.mp hsinv
      exact hs hs1
    have hzero : LinearMap.proj q ∘ₗ eO.conj ((orbitSubrep H ρ p₀).toRepresentation s) ∘ₗ
          LinearMap.single k (fun _ : O ↦ W) q = 0 := by
      ext v
      have hmem : (s : G)⁻¹ • q.1 ∈ O := (inv_smul_mem_orbit_iff H p₀ q.1 s).mpr q.2
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        LinearMap.zero_apply]
      change multiCosetRep H ρ m (s : G)
          (fun p ↦ if hp : p ∈ O then Pi.single (M := fun _ : O ↦ W) q v ⟨p, hp⟩ else 0) q.1 = 0
      rw [multiCosetRep_apply, dite_eq_left hmem, Pi.single_eq_of_ne hne, map_zero]
    rw [hzero, map_zero]

/-- If `m + 2` conjugates `g j H (g j)⁻¹` of a subgroup `H` of a finite group `G` intersect
trivially, then over any field `k` of characteristic zero and for any finite-dimensional
representations `ρ₁` and `ρ₂` of `H`, the normalized pairing of `(Ind_H^G χ_{ρ₁}) · χ_H^m` with
`Ind_H^G χ_{ρ₂}` equals `(n : k)` for a natural number `n ≥ dim_k W₁ * dim_k W₂`. -/
theorem exists_nat_pairing_indClassFun_mul_pow_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} {W₁ : Type w₁} {W₂ : Type w₂}
    [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    (H : _root_.Subgroup G) (ρ₁ : Representation k H W₁) (ρ₂ : Representation k H W₂)
    {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    ∃ n : ℕ,
      Module.finrank k W₁ * Module.finrank k W₂ ≤ n ∧
        (Nat.card G : k)⁻¹ *
            ∑ x : G,
              (H.indClassFun ρ₁.character x * H.indClassFun (1 : H → k) x ^ m) *
                H.indClassFun ρ₂.character x⁻¹ =
          (n : k) := by
  classical
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hH_ne : (Nat.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card H : k) := invertibleOfNonzero hH_ne
  let σ := multiCosetRep H ρ₁ m
  let p₀ := shiftedCosetTuple H g
  have hreg : MulAction.IsRegularTuple H p₀ :=
    (isRegularTuple_shiftedCosetTuple_iff H g).mpr hg
  let M₁ := orbitSubrep H ρ₁ p₀
  let M₂ := complOrbitSubrep H ρ₁ p₀
  let r : ℕ := Module.finrank k (Representation.IntertwiningMap ρ₂ M₂.toRepresentation)
  refine ⟨Module.finrank k W₁ * Module.finrank k W₂ + r, Nat.le_add_right _ _, ?_⟩
  have hcf₂ : ((TauCeti.ClassFunction.ofCharacter ρ₂ : TauCeti.ClassFunction k H) : H → k) =
      ρ₂.character := funext (TauCeti.ClassFunction.ofCharacter_apply ρ₂)
  have hsum_eq :
      (Nat.card G : k)⁻¹ *
          ∑ x : G,
            (H.indClassFun ρ₁.character x * H.indClassFun (1 : H → k) x ^ m) *
              H.indClassFun ρ₂.character x⁻¹ =
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter σ)
          (H.indClassFunction (TauCeti.ClassFunction.ofCharacter ρ₂)) := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [TauCeti.ClassFunction.ofCharacter_apply, _root_.Subgroup.indClassFunction_apply, hcf₂,
      character_multiCosetRep]
  have hcomap :
      TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofCharacter σ) =
        TauCeti.ClassFunction.ofCharacter M₁.toRepresentation +
          TauCeti.ClassFunction.ofCharacter M₂.toRepresentation := by
    have hchar := Subrepresentation.char_add_eq_of_isCompl (isCompl_orbitSubrep H ρ₁ p₀)
    ext s
    rw [TauCeti.ClassFunction.comap_apply, Submodule.coe_add, Pi.add_apply,
      TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofCharacter_apply,
      TauCeti.ClassFunction.ofCharacter_apply]
    exact (congrFun hchar s).symm
  have hpair₁ :
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter M₁.toRepresentation)
          (TauCeti.ClassFunction.ofCharacter ρ₂) =
        ((Module.finrank k W₁ * Module.finrank k W₂ : ℕ) : k) := by
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter,
      Finset.sum_eq_single (1 : H)
        (fun s _ hs ↦ by
          dsimp only [M₁]
          rw [character_orbitSubrep_of_isRegularTuple H ρ₁ hreg s, ite_eq_right hs, zero_mul])
        (fun h1 ↦ absurd (Finset.mem_univ (1 : H)) h1)]
    dsimp only [M₁]
    rw [character_orbitSubrep_of_isRegularTuple H ρ₁ hreg 1, ite_eq_left rfl, inv_one,
      Representation.char_one, Nat.cast_mul, Nat.cast_mul]
    calc (Nat.card H : k)⁻¹ *
          (((Nat.card H : k) * (Module.finrank k W₁ : k)) * (Module.finrank k W₂ : k))
        = ((Nat.card H : k)⁻¹ * (Nat.card H : k)) *
            ((Module.finrank k W₁ : k) * (Module.finrank k W₂ : k)) := by ring
      _ = (Module.finrank k W₁ : k) * (Module.finrank k W₂ : k) := by
          rw [inv_mul_cancel₀ hH_ne, one_mul]
  have hpair₂ :
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter M₂.toRepresentation)
          (TauCeti.ClassFunction.ofCharacter ρ₂) =
        (r : k) :=
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank M₂.toRepresentation ρ₂
  rw [hsum_eq, TauCeti.ClassFunction.characterPairing_symm, TauCeti.characterPairing_ind hG,
    TauCeti.ClassFunction.characterPairing_symm, hcomap, map_add, LinearMap.add_apply,
    hpair₁, hpair₂, Nat.cast_add]

/-- Over a field `k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G`
intersect trivially, then for all finite-dimensional representations `ρ₁` and `ρ₂` of `H` of
positive dimension, the normalized pairing of `(Ind_H^G χ_{ρ₁}) · χ_H^m` with `Ind_H^G χ_{ρ₂}` is
nonzero. -/
theorem pairing_indClassFun_mul_pow_ne_zero_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} {W₁ : Type w₁} {W₂ : Type w₂}
    [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    (H : _root_.Subgroup G) {ρ₁ : Representation k H W₁} {ρ₂ : Representation k H W₂}
    (hd₁ : 0 < Module.finrank k W₁) (hd₂ : 0 < Module.finrank k W₂)
    {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    (Nat.card G : k)⁻¹ *
        ∑ x : G,
          (H.indClassFun ρ₁.character x * H.indClassFun (1 : H → k) x ^ m) *
            H.indClassFun ρ₂.character x⁻¹ ≠
      0 := by
  obtain ⟨n, hn_le, hn_eq⟩ :=
    exists_nat_pairing_indClassFun_mul_pow_of_iInf_conj_eq_bot H ρ₁ ρ₂ hg
  rw [hn_eq, Nat.cast_ne_zero]
  exact (lt_of_lt_of_le (Nat.mul_pos hd₁ hd₂) hn_le).ne'

/-- Bundled `FDRep` form of multi-coset character positivity: if `m + 2` conjugates of `H` in `G`
intersect trivially, then for any `V₁ V₂ : FDRep k H`, `characterPairing` of
`(Ind_H^G χ_{V₁}) · χ_H^m` with `Ind_H^G χ_{V₂}` equals `(n : k)` with
`Module.finrank k V₁ * Module.finrank k V₂ ≤ n`. -/
theorem exists_nat_characterPairing_indFDRep_mul_pow
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) (V₁ V₂ : FDRep k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    ∃ n : ℕ,
      Module.finrank k V₁ * Module.finrank k V₂ ≤ n ∧
        TauCeti.ClassFunction.characterPairing
            ⟨fun x ↦ (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁)).1 x *
                (ClassFunction.pow
                  (indIrreducibleCharacter H
                    (KulshammerGraph.trivialIrreducibleCharacter k H)) m).1 x,
              TauCeti.ClassFunction.mem_iff.mpr fun x y ↦ by
                rw [TauCeti.ClassFunction.mem_iff.mp
                    (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁)).2 x y,
                  TauCeti.ClassFunction.mem_iff.mp
                    (ClassFunction.pow
                      (indIrreducibleCharacter H
                        (KulshammerGraph.trivialIrreducibleCharacter k H)) m).2 x y]⟩
            (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₂)) =
          (n : k) := by
  obtain ⟨n, hn_le, hn_eq⟩ :=
    exists_nat_pairing_indClassFun_mul_pow_of_iInf_conj_eq_bot H V₁.ρ V₂.ρ hg
  have hcf (V : FDRep k H) :
      ((TauCeti.ClassFunction.ofFDRep V : TauCeti.ClassFunction k H) : H → k) =
        Representation.character V.ρ :=
    funext fun s ↦ (TauCeti.ClassFunction.ofFDRep_apply V s).trans (FDRep.character_ρ V s).symm
  refine ⟨n, hn_le, ?_⟩
  rw [TauCeti.ClassFunction.characterPairing_apply, ← hn_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [_root_.Subgroup.indClassFunction_apply, ClassFunction.pow_apply,
    indIrreducibleCharacter_apply, KulshammerGraph.coe_trivialIrreducibleCharacter, hcf]

/-- Bundled `FDRep` nonvanishing form of multi-coset character positivity for `V₁ V₂ : FDRep k H`
of positive dimension over a characteristic-zero field `k`. -/
theorem characterPairing_indFDRep_mul_pow_ne_zero_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) {V₁ V₂ : FDRep k H}
    (hd₁ : 0 < Module.finrank k V₁) (hd₂ : 0 < Module.finrank k V₂)
    {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    TauCeti.ClassFunction.characterPairing
        ⟨fun x ↦ (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁)).1 x *
            (ClassFunction.pow
              (indIrreducibleCharacter H
                (KulshammerGraph.trivialIrreducibleCharacter k H)) m).1 x,
          TauCeti.ClassFunction.mem_iff.mpr fun x y ↦ by
            rw [TauCeti.ClassFunction.mem_iff.mp
                (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁)).2 x y,
              TauCeti.ClassFunction.mem_iff.mp
                (ClassFunction.pow
                  (indIrreducibleCharacter H
                    (KulshammerGraph.trivialIrreducibleCharacter k H)) m).2 x y]⟩
        (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₂)) ≠
      0 := by
  obtain ⟨n, hn_le, hn_eq⟩ := exists_nat_characterPairing_indFDRep_mul_pow H V₁ V₂ hg
  rw [hn_eq, Nat.cast_ne_zero]
  exact (lt_of_lt_of_le (Nat.mul_pos hd₁ hd₂) hn_le).ne'

/-- Quantitative multi-coset character positivity for irreducible characters
`α β : TauCeti.irreducibleCharacters k H` over any field `k` of characteristic zero. -/
theorem exists_pos_nat_characterPairing_indIrreducible_mul_pow
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    ∃ n : ℕ,
      0 < n ∧
        TauCeti.ClassFunction.characterPairing
            ⟨fun x ↦ (indIrreducibleCharacter H α).1 x *
                (ClassFunction.pow
                  (indIrreducibleCharacter H
                    (KulshammerGraph.trivialIrreducibleCharacter k H)) m).1 x,
              TauCeti.ClassFunction.mem_iff.mpr fun x y ↦ by
                rw [TauCeti.ClassFunction.mem_iff.mp (indIrreducibleCharacter H α).2 x y,
                  TauCeti.ClassFunction.mem_iff.mp
                    (ClassFunction.pow
                      (indIrreducibleCharacter H
                        (KulshammerGraph.trivialIrreducibleCharacter k H)) m).2 x y]⟩
            (indIrreducibleCharacter H β) =
          (n : k) := by
  obtain ⟨n₁, ρ₁, hρ₁, hchar₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp α.2
  obtain ⟨n₂, ρ₂, hρ₂, hchar₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp β.2
  have _ : Nontrivial (Fin n₁ → k) := hρ₁.nontrivial
  have _ : Nontrivial (Fin n₂ → k) := hρ₂.nontrivial
  obtain ⟨n, hn_le, hn_eq⟩ :=
    exists_nat_pairing_indClassFun_mul_pow_of_iInf_conj_eq_bot H ρ₁ ρ₂ hg
  refine ⟨n, lt_of_lt_of_le (Nat.mul_pos Module.finrank_pos Module.finrank_pos) hn_le, ?_⟩
  rw [TauCeti.ClassFunction.characterPairing_apply, ← hn_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [indIrreducibleCharacter_apply, ClassFunction.pow_apply,
    KulshammerGraph.coe_trivialIrreducibleCharacter, hchar₁, hchar₂]

/-- Nonvanishing multi-coset character positivity for irreducible characters
`α β : TauCeti.irreducibleCharacters k H`, phrased via `TauCeti.ClassFunction.characterPairing`. -/
theorem characterPairing_indIrreducible_mul_pow_ne_zero_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    TauCeti.ClassFunction.characterPairing
        ⟨fun x ↦ (indIrreducibleCharacter H α).1 x *
            (ClassFunction.pow
              (indIrreducibleCharacter H
                (KulshammerGraph.trivialIrreducibleCharacter k H)) m).1 x,
          TauCeti.ClassFunction.mem_iff.mpr fun x y ↦ by
            rw [TauCeti.ClassFunction.mem_iff.mp (indIrreducibleCharacter H α).2 x y,
              TauCeti.ClassFunction.mem_iff.mp
                (ClassFunction.pow
                  (indIrreducibleCharacter H
                    (KulshammerGraph.trivialIrreducibleCharacter k H)) m).2 x y]⟩
        (indIrreducibleCharacter H β) ≠
      0 := by
  obtain ⟨n, hn_pos, hn_eq⟩ := exists_pos_nat_characterPairing_indIrreducible_mul_pow H α β hg
  rw [hn_eq, Nat.cast_ne_zero]
  exact hn_pos.ne'

/-- Explicit normalized-sum form of multi-coset character positivity for irreducible characters
`α β : TauCeti.irreducibleCharacters k H` over any characteristic-zero field `k`. -/
theorem pairing_indIrreducibleCharacter_mul_pow_ne_zero_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    (Nat.card G : k)⁻¹ *
        ∑ x : G,
          (H.indClassFun α.1 x * H.indClassFun (1 : H → k) x ^ m) * H.indClassFun β.1 x⁻¹ ≠
      0 := by
  have h := characterPairing_indIrreducible_mul_pow_ne_zero_of_iInf_conj_eq_bot H α β hg
  rw [TauCeti.ClassFunction.characterPairing_apply] at h
  simpa only [indIrreducibleCharacter_apply, ClassFunction.pow_apply,
    KulshammerGraph.coe_trivialIrreducibleCharacter] using h

/-- Sharpness benchmark for the trivial-intersection hypothesis: on `G = Multiplicative (ZMod 2)`
with `H = ⊤` (where every conjugate intersection equals `⊤ ≠ ⊥`), the trivial character and the
nontrivial `±1`-character have zero pairing `(Ind_H^G α) · χ_H^m` against `Ind_H^G β` for every
`m : ℕ`. -/
theorem top_zmod_two_pairing_mul_pow_eq_zero :
    let G := Multiplicative (ZMod 2)
    let H : _root_.Subgroup G := ⊤
    ∃ α β : TauCeti.irreducibleCharacters ℚ H,
      α ≠ β ∧
        ∀ m : ℕ,
          (Nat.card G : ℚ)⁻¹ *
              ∑ x : G,
                (H.indClassFun α.1 x * H.indClassFun (1 : H → ℚ) x ^ m) *
                  H.indClassFun β.1 x⁻¹ =
            0 := by
  dsimp only
  let ϕG : Multiplicative (ZMod 2) →* ℤˣ :=
    { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
      map_one' := rfl
      map_mul' := by decide }
  let α : TauCeti.irreducibleCharacters ℚ (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))) :=
    KulshammerGraph.trivialIrreducibleCharacter ℚ _
  let β : TauCeti.irreducibleCharacters ℚ (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))) :=
    MulAction.pmOneIrreducibleCharacter ℚ
      (ϕG.comp (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))).subtype)
  have hne : α ≠ β := by
    intro heq
    have hval := congrFun (congrArg Subtype.val heq) ⟨Multiplicative.ofAdd 1, trivial⟩
    rw [KulshammerGraph.trivialIrreducibleCharacter_apply,
      MulAction.pmOneIrreducibleCharacter_apply,
      MonoidHom.comp_apply, _root_.Subgroup.coe_subtype] at hval
    have hϕ1 : ϕG (Multiplicative.ofAdd 1) = -1 := rfl
    rw [hϕ1] at hval
    norm_num at hval
  refine ⟨α, β, hne, fun m ↦ ?_⟩
  have hind1 : ∀ x : Multiplicative (ZMod 2),
      (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))).indClassFun
        (1 : (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))) → ℚ) x = 1 := fun x ↦
    _root_.Subgroup.indClassFun_top (fun _ _ ↦ rfl) x
  have hindα : ∀ x : Multiplicative (ZMod 2),
      (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))).indClassFun α.1 x = 1 := fun x ↦ by
    rw [KulshammerGraph.coe_trivialIrreducibleCharacter]
    exact _root_.Subgroup.indClassFun_top (fun _ _ ↦ rfl) x
  have hindβ : ∀ x : Multiplicative (ZMod 2),
      (⊤ : _root_.Subgroup (Multiplicative (ZMod 2))).indClassFun β.1 x = ((ϕG x : ℤ) : ℚ) :=
    fun x ↦ by
      rw [_root_.Subgroup.indClassFun_top
        (TauCeti.ClassFunction.mem_iff.mp
          (TauCeti.mem_classFunction_of_mem_irreducibleCharacters β.2)) x,
        MulAction.pmOneIrreducibleCharacter_apply, MonoidHom.comp_apply,
        _root_.Subgroup.coe_subtype]
  simp only [hind1, hindα, hindβ, one_pow, one_mul]
  have hsum : (∑ x : Multiplicative (ZMod 2), ((ϕG x⁻¹ : ℤ) : ℚ)) = 0 := by
    rw [← Multiplicative.ofAdd.sum_comp]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : ϕG (Multiplicative.ofAdd (0 : ZMod 2))⁻¹ = 1 := by
      rw [ofAdd_zero, inv_one]; rfl
    have h1 : ϕG (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = -1 := by
      have hn : -(1 : ZMod 2) = 1 := by decide
      rw [← ofAdd_neg, hn]; rfl
    rw [h0, h1]
    norm_num
  rw [hsum, mul_zero]

end MultiCosetPairing

/-! ### Section 3: Core-Free Base-Size Dichotomy and Faithful Transitive Stabilizers -/

section CoreFreeBaseSize

/-- Every core-free subgroup `H` (`H.normalCore = ⊥`) of a nontrivial finite group `G` has strictly
positive subgroup base size `0 < baseSize H`. -/
theorem baseSize_pos_of_normalCore_eq_bot {G : Type v} [Group G] [Finite G] [Nontrivial G]
    {H : _root_.Subgroup G} (hcore : H.normalCore = ⊥) :
    0 < baseSize H := by
  have hne_top : H ≠ ⊤ := by
    rintro rfl
    rw [_root_.Subgroup.normalCore_eq_self] at hcore
    exact bot_ne_top hcore.symm
  exact Nat.pos_of_ne_zero (mt (baseSize_eq_zero_iff H).mp hne_top)

/-- If a core-free subgroup `H` (`H.normalCore = ⊥`) of a finite group `G` has `baseSize H ≤ 1`,
then `H = ⊥`. -/
theorem eq_bot_of_baseSize_le_one_of_normalCore_eq_bot {G : Type v} [Group G] [Finite G]
    {H : _root_.Subgroup G} (hb : baseSize H ≤ 1) (hcore : H.normalCore = ⊥) :
    H = ⊥ := by
  obtain ⟨g, hg⟩ := (baseSize_le_iff_exists_iInf_conj_eq_normalCore H 1).mp hb
  rw [hcore] at hg
  rw [_root_.Subgroup.eq_bot_iff_forall]
  intro h hh
  have hmem : g 0 * h * (g 0)⁻¹ ∈ ⨅ i : Fin 1, H.map (MulAut.conj (g i)).toMonoidHom :=
    _root_.Subgroup.mem_iInf.mpr fun i ↦ by
      fin_cases i
      exact _root_.Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
  rw [hg, _root_.Subgroup.mem_bot] at hmem
  exact (MulAut.conj (g 0)).injective (by simpa [MulAut.conj_apply] using hmem)

/-- If a core-free subgroup `H` (`H.normalCore = ⊥`) of a finite group `G` satisfies
`2 ≤ baseSize H`, then there exist `(baseSize H - 2) + 2` conjugates of `H` in `G` intersecting
trivially. -/
theorem exists_iInf_conj_eq_bot_of_two_le_baseSize {G : Type v} [Group G] [Finite G]
    {H : _root_.Subgroup G} (hb : 2 ≤ baseSize H) (hcore : H.normalCore = ⊥) :
    ∃ g : Fin ((baseSize H - 2) + 2) → G,
      ⨅ j : Fin ((baseSize H - 2) + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥ := by
  have heq : (baseSize H - 2) + 2 = baseSize H := Nat.sub_add_cancel hb
  obtain ⟨g, hg⟩ :=
    (baseSize_le_iff_exists_iInf_conj_eq_normalCore H
      ((baseSize H - 2) + 2)).mp heq.ge
  exact ⟨g, hg.trans hcore⟩

end CoreFreeBaseSize

end Subgroup

namespace MulAction

open _root_.MulAction

section FaithfulTransitiveStabilizer

private lemma stabilizer_normalCore_eq_bot_aux (G : Type v) {Ω : Type w} [Group G]
    [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω] (ω : Ω) :
    (stabilizer G ω).normalCore = ⊥ := by
  rw [_root_.Subgroup.eq_bot_iff_forall]
  intro x hx
  refine eq_of_smul_eq_smul (α := Ω) fun y ↦ ?_
  obtain ⟨g, rfl⟩ := exists_smul_eq G ω y
  have hxg : g⁻¹ * x * g ∈ stabilizer G ω := by
    rw [_root_.Subgroup.normalCore_eq_iInf_map_conj, _root_.Subgroup.mem_iInf] at hx
    obtain ⟨u, hu, hux⟩ := _root_.Subgroup.mem_map.mp (hx g)
    have heq : g⁻¹ * x * g = u := by
      rw [← hux]
      change g⁻¹ * (g * u * g⁻¹) * g = u
      group
    rwa [heq]
  calc x • (g • ω) = (x * g) • ω := (mul_smul x g ω).symm
    _ = (g * (g⁻¹ * x * g)) • ω := congrArg (· • ω) (by group)
    _ = g • ((g⁻¹ * x * g) • ω) := mul_smul g (g⁻¹ * x * g) ω
    _ = g • ω := by rw [mem_stabilizer_iff.mp hxg]
    _ = (1 : G) • (g • ω) := (one_smul G (g • ω)).symm

private noncomputable def quotientNormalCoreStabilizerEquiv (G : Type v) {Ω : Type w} [Group G]
    [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω] (ω : Ω) :
    (G ⧸ (stabilizer G ω).normalCore ≃* G) × (G ⧸ stabilizer G ω ≃ Ω) :=
  let H := stabilizer G ω
  let hcore : H.normalCore.map (_root_.MulEquiv.refl G).toMonoidHom = ⊥ :=
    (_root_.Subgroup.map_id H.normalCore).trans (stabilizer_normalCore_eq_bot_aux G ω)
  ((QuotientGroup.congr H.normalCore ⊥ (_root_.MulEquiv.refl G) hcore).trans
      QuotientGroup.quotientBot,
    { toFun := fun q ↦ Quotient.liftOn' q (fun g ↦ g • ω) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        calc a • ω = a • ((a⁻¹ * b) • ω) := by rw [mem_stabilizer_iff.mp hmem]
          _ = b • ω := by rw [← mul_smul, mul_inv_cancel_left]
      invFun := fun y ↦ QuotientGroup.mk (exists_smul_eq G ω y).choose
      left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        let c := (exists_smul_eq G ω (g • ω)).choose
        have hc : c • ω = g • ω := (exists_smul_eq G ω (g • ω)).choose_spec
        change QuotientGroup.mk c = QuotientGroup.mk g
        rw [QuotientGroup.eq, mem_stabilizer_iff, mul_smul, ← hc, inv_smul_smul]
      right_inv := fun y ↦ (exists_smul_eq G ω y).choose_spec })

open scoped PaperLib.Subgroup

private lemma quotientNormalCoreStabilizerEquiv_equivariant (G : Type v) {Ω : Type w} [Group G]
    [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω] (ω : Ω)
    (q : G ⧸ (stabilizer G ω).normalCore) (x : G ⧸ stabilizer G ω) :
    (quotientNormalCoreStabilizerEquiv G ω).2 (q • x) =
      (quotientNormalCoreStabilizerEquiv G ω).1 q •
        (quotientNormalCoreStabilizerEquiv G ω).2 x :=
  QuotientGroup.induction_on q fun g ↦ QuotientGroup.induction_on x fun a ↦ mul_smul g a ω

/-- For any faithful transitive action of a group `G` on `Ω` and any point `ω : Ω`, the subgroup
base size `Subgroup.baseSize (stabilizer G ω)` coincides with `baseSize G Ω`. -/
@[simp]
theorem stabilizer_baseSize_eq (G : Type v) {Ω : Type w} [Group G] [_root_.MulAction G Ω]
    [_root_.MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω] (ω : Ω) :
    Subgroup.baseSize (stabilizer G ω) = baseSize G Ω := by
  rw [Subgroup.baseSize_def]
  exact baseSize_congr (quotientNormalCoreStabilizerEquiv G ω).1
    (quotientNormalCoreStabilizerEquiv G ω).2
    (quotientNormalCoreStabilizerEquiv_equivariant G ω)

/-- For any faithful transitive action of a group `G` on `Ω` and any point `ω : Ω`, the subgroup
regular orbit count `Subgroup.regularOrbitCount (stabilizer G ω) m` equals
`regularOrbitCount G Ω m`. -/
@[simp]
theorem stabilizer_regularOrbitCount_eq (G : Type v) {Ω : Type w} [Group G] [_root_.MulAction G Ω]
    [_root_.MulAction.IsPretransitive G Ω] [FaithfulSMul G Ω] (ω : Ω) (m : ℕ) :
    Subgroup.regularOrbitCount (stabilizer G ω) m = regularOrbitCount G Ω m := by
  rw [Subgroup.regularOrbitCount_def]
  exact regularOrbitCount_congr (quotientNormalCoreStabilizerEquiv G ω).1
    (quotientNormalCoreStabilizerEquiv G ω).2
    (quotientNormalCoreStabilizerEquiv_equivariant G ω) m

end FaithfulTransitiveStabilizer

/-! ### Section 4: `S₃` Point Stabilizer Sharpness and Subsingleton Counterexample -/

section PermFinThreeAndSubsingleton

/-- In the natural action of `Equiv.Perm (Fin 3)` on `Fin 3`, the point stabilizer of `2 : Fin 3`
is the order-two subgroup generated by the transposition `Equiv.swap 0 1`. -/
theorem stabilizer_perm_fin_three_two :
    stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) =
      _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
  apply le_antisymm
  · have hor : ∀ τ : Equiv.Perm (Fin 3), τ 2 = 2 → τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    intro σ hσ
    rcases hor σ (mem_stabilizer_iff.mp hσ) with rfl | rfl
    · exact _root_.Subgroup.one_mem _
    · exact _root_.Subgroup.mem_zpowers _
  · exact _root_.Subgroup.zpowers_le.mpr (by decide)

/-- Over an algebraically closed field `k` of characteristic zero, the Külshammer graph of every
point stabilizer `stabilizer (Equiv.Perm (Fin 3)) ω` (`ω : Fin 3`) is the complete graph `⊤`. -/
theorem kulshammerGraph_stabilizer_perm_fin_three_eq_top (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (ω : Fin 3) :
    Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω) = ⊤ := by
  have htwo :
      Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) = ⊤ := by
    let H := stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    let g : Fin 2 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 2]
    have hg : ⨅ j : Fin 2,
        H.map (MulAut.conj (g j) : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) = ⊥ := by
      rw [_root_.Subgroup.eq_bot_iff_forall]
      intro σ hσ
      rw [_root_.Subgroup.mem_iInf] at hσ
      obtain ⟨u₀, hu₀, hσ₀⟩ := _root_.Subgroup.mem_map.mp (hσ 0)
      obtain ⟨u₁, hu₁, hσ₁⟩ := _root_.Subgroup.mem_map.mp (hσ 1)
      have h0_lem : ∀ u : Equiv.Perm (Fin 3), u 2 = 2 →
          (Equiv.swap (0 : Fin 3) 2 * u * (Equiv.swap (0 : Fin 3) 2)⁻¹) (0 : Fin 3) = 0 := by
        decide
      have h1_lem : ∀ τ : Equiv.Perm (Fin 3), τ 2 = 2 → τ 0 = 0 → τ = 1 := by decide
      have hfix2 : σ 2 = 2 := by
        have hσ₀' : g 0 * u₀ * (g 0)⁻¹ = σ := hσ₀
        have hg0 : g 0 = 1 := rfl
        rw [hg0, one_mul, inv_one, mul_one] at hσ₀'
        rw [← hσ₀']
        exact mem_stabilizer_iff.mp hu₀
      have hfix0 : σ 0 = 0 := by
        have hσ₁' : g 1 * u₁ * (g 1)⁻¹ = σ := hσ₁
        have hg1 : g 1 = Equiv.swap 0 2 := rfl
        rw [hg1] at hσ₁'
        rw [← hσ₁']
        exact h0_lem u₁ (mem_stabilizer_iff.mp hu₁)
      exact h1_lem σ hfix2 hfix0
    ext α β
    rw [SimpleGraph.top_adj, Subgroup.kulshammerGraph_adj_iff_characterPairing,
      and_iff_left_iff_imp]
    intro _
    have hpair := Subgroup.pairing_indIrreducibleCharacter_mul_pow_ne_zero_of_iInf_conj_eq_bot
      H α β (m := 0) hg
    rw [TauCeti.ClassFunction.characterPairing_apply]
    simpa only [Subgroup.indIrreducibleCharacter_apply, pow_zero, mul_one] using hpair
  let φ := kulshammerGraphIsoStabilizer k (Equiv.Perm (Fin 3)) (2 : Fin 3) ω
  have htop2 (u v) :
      (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))).Adj u v ↔
        u ≠ v := by
    rw [htwo, SimpleGraph.top_adj]
  ext α β
  rw [← φ.symm.map_rel_iff, htop2, SimpleGraph.top_adj, φ.symm.injective.ne_iff]

/-- Over an algebraically closed field `k` of characteristic zero, the Külshammer graph of every
point stabilizer `stabilizer (Equiv.Perm (Fin 3)) ω` (`ω : Fin 3`) is connected and has diameter
`1`, achieving equality `diam + 1 = baseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2`. -/
theorem diam_kulshammerGraph_stabilizer_perm_fin_three (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (ω : Fin 3) :
    (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω)).Connected ∧
      (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω)).diam = 1 ∧
      (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω)).diam + 1 =
        baseSize (Equiv.Perm (Fin 3)) (Fin 3) := by
  let H2 := stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
  have _ : Nontrivial (TauCeti.irreducibleCharacters k H2) := by
    refine ⟨⟨KulshammerGraph.trivialIrreducibleCharacter k H2,
      pmOneIrreducibleCharacter k (Equiv.Perm.sign.comp H2.subtype), fun heq ↦ ?_⟩⟩
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ H2 := by decide
    have hval := congrFun (congrArg Subtype.val heq) ⟨Equiv.swap 0 1, hs⟩
    rw [KulshammerGraph.trivialIrreducibleCharacter_apply, pmOneIrreducibleCharacter_apply,
      MonoidHom.comp_apply, _root_.Subgroup.coe_subtype, Equiv.Perm.sign_swap (by decide)] at hval
    norm_num at hval
  have _ : Nontrivial (TauCeti.irreducibleCharacters k (stabilizer (Equiv.Perm (Fin 3)) ω)) :=
    (kulshammerGraphIsoStabilizer k (Equiv.Perm (Fin 3)) (2 : Fin 3) ω).toEquiv.symm.nontrivial
  have htop := kulshammerGraph_stabilizer_perm_fin_three_eq_top k ω
  have hconn : (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω)).Connected := by
    rw [htop]
    exact SimpleGraph.connected_top
  have hdiam : (Subgroup.kulshammerGraph k (stabilizer (Equiv.Perm (Fin 3)) ω)).diam = 1 := by
    rw [htop]
    obtain ⟨u, v, huv⟩ := exists_pair_ne
      (TauCeti.irreducibleCharacters k (stabilizer (Equiv.Perm (Fin 3)) ω))
    have hediam : (⊤ : SimpleGraph
        (TauCeti.irreducibleCharacters k (stabilizer (Equiv.Perm (Fin 3)) ω))).ediam = 1 := by
      apply le_antisymm
      · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · exact ((SimpleGraph.edist_eq_one_iff_adj (G := ⊤)).mpr hxy).le
      · rw [← (SimpleGraph.edist_eq_one_iff_adj (G := ⊤)).mpr huv]
        exact SimpleGraph.edist_le_ediam
    rw [SimpleGraph.diam, hediam]
    rfl
  have hb3 : baseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
    have hreg2 : IsRegularTuple (Equiv.Perm (Fin 3))
        (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 3) else 1) :=
      (isRegularTuple_iff_forall_smul_eq _ _).mpr <| by decide
    have hfix : ∀ x : Fin 3, ∃ σ : Equiv.Perm (Fin 3), σ ≠ 1 ∧ σ x = x := by decide
    have hgt1 : 1 < baseSize (Equiv.Perm (Fin 3)) (Fin 3) := by
      by_contra h; push Not at h
      obtain ⟨f, hf⟩ := exists_isRegularTuple_of_baseSize_le h
      obtain ⟨σ, hσne, hσfix⟩ := hfix (f 0)
      exact hσne ((isRegularTuple_iff_forall_smul_eq _ _).mp hf σ
        fun i ↦ by fin_cases i; exact hσfix)
    exact le_antisymm (baseSize_le_of_isRegularTuple hreg2) hgt1
  exact ⟨hconn, hdiam, by rw [hdiam, hb3]⟩

end PermFinThreeAndSubsingleton

end MulAction

namespace Subgroup

/-- Necessity of `[Nontrivial G]` in the Fritzsche--Külshammer--Reiche bound: for any subsingleton
group `G` (`|G| = 1`), any field `k`, and any subgroup `H ≤ G`, `H` is core-free with a connected
Külshammer graph of diameter `0`, whereas `baseSize H = 0`, so `diam + 1 ≤ baseSize H` fails. -/
theorem subsingleton_diam_kulshammerGraph_succ_gt_baseSize (k : Type u) {G : Type v}
    [Field k] [Group G] [Subsingleton G] (H : _root_.Subgroup G) :
    H.normalCore = ⊥ ∧
      (kulshammerGraph k H).Connected ∧
      (kulshammerGraph k H).diam = 0 ∧
      baseSize H = 0 ∧
      ¬ ((kulshammerGraph k H).diam + 1 ≤ baseSize H) := by
  have hHbot : H = ⊥ := Subsingleton.elim H ⊥
  subst hHbot
  have hcore : (⊥ : _root_.Subgroup G).normalCore = ⊥ := Subsingleton.elim _ _
  have hconn : (kulshammerGraph k (⊥ : _root_.Subgroup G)).Connected :=
    bot_kulshammerGraph_connected k
  have hdiam : (kulshammerGraph k (⊥ : _root_.Subgroup G)).diam = 0 :=
    diam_bot_kulshammerGraph k
  have _ : Subsingleton (G ⧸ (⊥ : _root_.Subgroup G).normalCore) :=
    ⟨fun q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun g₁ ↦
      QuotientGroup.induction_on q₂ fun g₂ ↦
        congrArg QuotientGroup.mk (Subsingleton.elim g₁ g₂)⟩
  have hb : baseSize (⊥ : _root_.Subgroup G) = 0 := by
    rw [baseSize_def]
    exact MulAction.baseSize_eq_zero_of_subsingleton
  exact ⟨hcore, hconn, hdiam, hb, by omega⟩

end Subgroup

end PaperLib
