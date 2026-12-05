module

public import PaperLib.RepresentationTheory.PadicGL.WittOrbit

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Parabolic-Mirabolic Decomposition, Stabilizer Subgroups, and Closed-Orbit Levi Images

The last-coordinate swap `swapLastUnit`, the disjoint `(P_{l,2n+1-l}, Q_{2n+1})` double-coset
decomposition `GL_{2n+1} = P Q ⊔ P ω Q`, the Grassmannian stabilizer `S_{k,a}`, Appendix A orbit
representatives (`oddOrbitRep1`, `oddOrbitRep2`, `OddOrbitIndex`, `oddOrbitRepOfIndex`) and
stabilizer subgroups (`oddOrbitStabH1`, `oddOrbitStabP1`, `oddOrbitStabH`, `oddOrbitStabP`),
stabilizer transitivity on the symplectic quotient fiber (`exists_stabilizer_orbit_fiber`), and
exact Levi projections of the closed-orbit stabilizers `P_{n,n+1} ∩ Sp_{2n}` and
`P_{n,n} ∩ P(Sp_{2n})`.

## Main declarations

* `PadicGL.swapLastUnit`, `PadicGL.swapLastUnit_inv`, `PadicGL.stdSpan_map_swapLastUnit`,
  `PadicGL.mirabolicDoubleCoset_decomp`.
* `PadicGL.grassmannStabilizer`, `PadicGL.grassmannStabilizer_def`,
  `PadicGL.mem_grassmannStabilizer_iff`.
* `PadicGL.oddOrbitRep1`, `PadicGL.oddOrbitFiberVec`, `PadicGL.oddOrbitRep2`,
  `PadicGL.OddOrbitIndex`, `PadicGL.oddOrbitRepOfIndex`.
* `PadicGL.oddOrbitStabH1`, `PadicGL.oddOrbitStabP1`, `PadicGL.oddOrbitStabH`,
  `PadicGL.oddOrbitStabP`, `PadicGL.omega_conj_mirabolic_mem`.
* `PadicGL.exists_stabilizer_orbit_fiber`.
* `PadicGL.siegelStabilizer_leviProj_range`, `PadicGL.evenClosedOrbitStab_leviProj_range`.
-/

@[expose] public section

open Matrix Finset Module
open scoped Pointwise

namespace PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Last-coordinate swap and `(P, Q)` double-coset decomposition -/

section StabilizerSubgroups

/-- The transposition $\omega = (l, 2n+1)$ in $\mathrm{GL}_{2n+1}(R)$ for $1 \le l \le 2n$. -/
def swapLastUnit (R : Type*) [CommRing R] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ 2 * n) :
    GL (Fin (2 * n + 1)) R :=
  permUnit R (Equiv.swap (⟨l - 1, by omega⟩ : Fin (2 * n + 1)) ⟨2 * n, by omega⟩)

/-- Defining matrix formula for `PadicGL.swapLastUnit`. -/
lemma swapLastUnit_def (R : Type*) [CommRing R] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ 2 * n) :
    (swapLastUnit R hl hln).val = Matrix.of fun i j : Fin (2 * n + 1) ↦
      if i = Equiv.swap (⟨l - 1, by omega⟩ : Fin (2 * n + 1)) ⟨2 * n, by omega⟩ j then 1 else 0 :=
  rfl

@[simp, grind =] lemma swapLastUnit_apply {R : Type*} [CommRing R] {n l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ 2 * n) (i j : Fin (2 * n + 1)) :
    (swapLastUnit R hl hln).val i j =
      if i = Equiv.swap (⟨l - 1, by omega⟩ : Fin (2 * n + 1)) ⟨2 * n, by omega⟩ j then 1 else 0 :=
  rfl

/-- `swapLastUnit` is an involution: $\omega^{-1} = \omega$. -/
@[simp] theorem swapLastUnit_inv (R : Type*) [CommRing R] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ 2 * n) :
    (swapLastUnit R hl hln)⁻¹ = swapLastUnit R hl hln :=
  Units.ext (by ext i j; rw [swapLastUnit, permUnit_inv_apply, permUnit_apply, Equiv.symm_swap])

lemma stdSpan_map_swapLastUnit {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ 2 * n) :
    (stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' (swapLastUnit F hl hln)⁻¹.val) =
      (stdSpan F (N := 2 * n) (l - 1)).map (liftOdd F n) ⊔
        (F ∙ Pi.single (Fin.last (2 * n)) (1 : F)) := by
  let σ : Equiv.Perm (Fin (2 * n + 1)) := Equiv.swap ⟨l - 1, by omega⟩ ⟨2 * n, by omega⟩
  have hmem : ∀ z : Fin (2 * n + 1) → F, z ∈ (stdSpan F (N := 2 * n) (l - 1)).map (liftOdd F n) ⊔
        (F ∙ Pi.single (Fin.last (2 * n)) (1 : F)) ↔
      ∀ i : Fin (2 * n + 1), l - 1 ≤ i.1 → i.1 < 2 * n → z i = 0 := fun z ↦ by
    simp only [Submodule.mem_sup, Submodule.mem_map, Submodule.mem_span_singleton]
    refine ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ i hi1 hi2
               simp [hi2, (mem_stdSpan_iff F).mp hu ⟨i.1, hi2⟩ hi1,
                 Pi.single_eq_of_ne (show i ≠ Fin.last (2 * n) from fun h ↦ by
                   have := congrArg Fin.val h; simp at this; omega)],
      fun hz ↦ ⟨liftOdd F n (projOdd F n z), ⟨projOdd F n z, (mem_stdSpan_iff F).mpr fun i hi ↦
          hz ⟨i.1, by omega⟩ hi i.2, rfl⟩, z (Fin.last (2 * n)) • Pi.single (Fin.last (2 * n)) 1,
        ⟨z (Fin.last (2 * n)), rfl⟩, funext fun i ↦ ?_⟩⟩
    by_cases hi : i.1 < 2 * n
    · simp [hi, Pi.single_eq_of_ne (show i ≠ Fin.last (2 * n) from fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega)]
    · rw [show i = Fin.last (2 * n) from Fin.ext (by simp; omega)]; simp
  ext z; rw [hmem z, swapLastUnit_inv F hl hln]; simp only [Submodule.mem_map, mem_stdSpan_iff]
  refine ⟨fun ⟨x, hx, hxe⟩ i hi1 hi2 ↦ hxe ▸ by
      change ((permUnit F σ).val.mulVec x) i = 0; rw [permUnit_mulVec, Equiv.symm_swap]
      apply hx; by_cases hil : i = ⟨l - 1, by omega⟩
      · rw [hil, Equiv.swap_apply_left]; dsimp; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hil (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)]
        have : i.1 ≠ l - 1 := fun h ↦ hil (Fin.ext h); omega,
    fun hz ↦ ⟨fun j ↦ z (σ j), fun j hj ↦ ?_, funext fun i ↦ ?_⟩⟩
  · dsimp only [σ]; by_cases hjl : j = ⟨l - 1, by omega⟩
    · exfalso; have := congrArg Fin.val hjl; dsimp at this; omega
    · by_cases hjn : j = ⟨2 * n, by omega⟩
      · rw [hjn, Equiv.swap_apply_right]; exact hz _ le_rfl (by dsimp; omega)
      · rw [Equiv.swap_apply_of_ne_of_ne hjl hjn]
        exact hz j (by omega) (by by_contra hge; exact hjn (Fin.ext (by dsimp; omega)))
  · change ((permUnit F σ).val.mulVec _) i = z i; rw [permUnit_mulVec]
    exact congrArg z (σ.apply_symm_apply i)

/-- **Mirabolic double-coset decomposition**: for $1 \le l \le n$,
$\mathrm{GL}_{2n+1}(F) = P_{l, 2n+1-l} Q_{2n+1} \sqcup P_{l, 2n+1-l} \omega Q_{2n+1}$. -/
theorem mirabolicDoubleCoset_decomp (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    let P : Set (GL (Fin (2 * n + 1)) F) :=
      (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set (GL (Fin (2 * n + 1)) F))
    let Q : Set (GL (Fin (2 * n + 1)) F) := (mirabolicSubgroup F (2 * n + 1) : Set _)
    let ω := swapLastUnit F (n := n) (l := l) hl (by omega)
    (P * Q) ∪ (P * {ω} * Q) = Set.univ ∧ Disjoint (P * Q) (P * {ω} * Q) := by
  intro P Q ω
  have hQ_mem : ∀ q : GL (Fin (2 * n + 1)) F, q ∈ mirabolicSubgroup F (2 * n + 1) ↔
      ∀ j : Fin (2 * n + 1), q.val ⟨2 * n, by omega⟩ j = if j.1 = 2 * n then 1 else 0 := fun q ↦ by
    rw [mem_mirabolicSubgroup_iff]; exact ⟨fun h j ↦ h (by omega) j, fun h _ j ↦ h j⟩
  refine ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_, Set.disjoint_left.mpr fun g hg1 hg2 ↦ ?_⟩
  · let W0 : Submodule F (Fin (2 * n + 1) → F) :=
      (stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' g.inv)
    have hW0_dim : finrank F W0 = l := by
      change finrank F ((stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' g⁻¹.val)) = l
      rw [glToLinEquiv_finrank_map g⁻¹, finrank_stdSpan F (by omega)]
    by_cases hzero : ∀ j : Fin l, g.inv ⟨2 * n, by omega⟩ ⟨j.1, by omega⟩ = 0
    · left; rw [mem_twoBlockParabolicFin_mul_iff (by omega) (mirabolicSubgroup F (2 * n + 1)) g]
      obtain ⟨hW_lift, hW_dim0⟩ := liftOdd_projOdd_of_last_zero (W := W0) fun _ ⟨x, hx, hxe⟩ ↦
        hxe ▸ by
          change (g.inv.mulVec x) ⟨2 * n, by omega⟩ = 0
          rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk : k.1 < l
          · rw [hzero ⟨k.1, hk⟩, zero_mul]
          · rw [(mem_stdSpan_iff F).mp hx k (not_lt.mp hk), mul_zero]
      obtain ⟨q0, hq0⟩ := exists_gl_map_subspace_eq (stdSpan F (N := 2 * n) l)
        (W0.map (projOdd F n)) (by rw [hW_dim0, hW0_dim, finrank_stdSpan F (by omega)])
      refine ⟨embedUpperLeft (2 * n) q0, embedUpperLeft_mem_mirabolicSubgroup q0, ?_⟩
      change W0 = (stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' (embedUpperLeft (2 * n) q0).val)
      rw [← hW_lift, ← hq0, ← stdSpan_map_liftOdd (by omega),
        ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; exact LinearMap.ext fun v ↦ (liftOdd_embedUpperLeft q0 v).symm
    · right; push Not at hzero; rcases hzero with ⟨j0, hj0⟩
      let w0 : Fin (2 * n + 1) → F := (g.inv ⟨2 * n, by omega⟩ ⟨j0.1, by omega⟩)⁻¹ •
        g.inv.mulVec (Pi.single (⟨j0.1, by omega⟩ : Fin (2 * n + 1)) 1)
      have hw0_W : w0 ∈ W0 := Submodule.smul_mem _ _ <| Submodule.mem_map_of_mem <|
        (mem_stdSpan_iff F).mpr fun i hi ↦
          Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1
      have hw0_1 : w0 (Fin.last (2 * n)) = 1 := by
        dsimp only [w0, Pi.smul_apply, smul_eq_mul]
        rw [Matrix.mulVec_single_one, Matrix.col_apply]; exact inv_mul_cancel₀ hj0
      let Hhyp : Submodule F (Fin (2 * n + 1) → F) := stdSpan F (N := 2 * n + 1) (2 * n)
      let W1 : Submodule F (Fin (2 * n + 1) → F) := W0 ⊓ Hhyp
      have hW1_dim : finrank F W1 = l - 1 := by
        have hsup : W0 ⊔ Hhyp = ⊤ := eq_top_iff.mpr fun v _ ↦ by
          have hvH : v - v (Fin.last (2 * n)) • w0 ∈ Hhyp := (mem_stdSpan_iff F).mpr fun i hi ↦ by
            rw [show i = Fin.last (2 * n) from Fin.ext (by simp; omega)]; simp [hw0_1]
          rw [show v = v (Fin.last (2 * n)) • w0 + (v - v (Fin.last (2 * n)) • w0) by abel]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hw0_W) hvH
        have hs := Submodule.finrank_sup_add_finrank_inf_eq W0 Hhyp
        rw [hsup, finrank_top, finrank_fin_fun, hW0_dim, finrank_stdSpan F (by omega)] at hs
        change 2 * n + 1 + finrank F W1 = l + 2 * n at hs; omega
      obtain ⟨hW1_lift, hW1_dim0⟩ := liftOdd_projOdd_of_last_zero (W := W1) fun _ hw ↦
        (mem_stdSpan_iff F).mp hw.2 ⟨2 * n, by omega⟩ le_rfl
      obtain ⟨q0, hq0⟩ := exists_gl_map_subspace_eq (stdSpan F (N := 2 * n) (l - 1))
        (W1.map (projOdd F n)) (by rw [hW1_dim0, hW1_dim, finrank_stdSpan F (by omega)])
      let q : GL (Fin (2 * n + 1)) F :=
        unipotentLastCol F (projOdd F n w0) * embedUpperLeft (2 * n) q0
      have hq_mem : q ∈ mirabolicSubgroup F (2 * n + 1) :=
        Subgroup.mul_mem _ (unipotentLastCol_mem_mirabolicSubgroup _)
          (embedUpperLeft_mem_mirabolicSubgroup q0)
      have hmap_ωq : ((stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' ω⁻¹.val)).map
          (Matrix.toLin' q.val) = W0 := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (by
          rw [glToLinEquiv_finrank_map q, glToLinEquiv_finrank_map ω⁻¹,
            finrank_stdSpan F (by omega), hW0_dim])
        rw [stdSpan_map_swapLastUnit hl (by omega), Submodule.map_sup]; refine sup_le ?_ ?_
        · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hq0u : liftOdd F n (q0.val.mulVec u) ∈ W1 := by
            rw [← hW1_lift]; refine Submodule.mem_map_of_mem ?_
            rw [← hq0]; exact Submodule.mem_map_of_mem hu
          change ((unipotentLastCol F _).val * (embedUpperLeft (2 * n) q0).val).mulVec
            (liftOdd F n u) ∈ W0
          rw [← Matrix.mulVec_mulVec, liftOdd_embedUpperLeft, show
            (unipotentLastCol F (projOdd F n w0)).val.mulVec (liftOdd F n (q0.val.mulVec u)) =
            liftOdd F n (q0.val.mulVec u) from funext fun i ↦ by
              rw [unipotentLastCol_mulVec]; split_ifs <;> simp]
          exact hq0u.1
        · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
          have hq_eN : Matrix.toLin' q.val (Pi.single (Fin.last (2 * n)) 1) = w0 := funext fun i ↦
            by simp only [Matrix.toLin'_apply, q, Units.val_mul, ← Matrix.mulVec_mulVec,
                 unipotentLastCol_mulVec, embedUpperLeft_mulVec]
               by_cases hi : i.1 < 2 * n
               · simp [hi, Matrix.mulVec, dotProduct, Fin.castSucc_ne_last]
               · rw [show i = Fin.last (2 * n) from Fin.ext (by simp; omega)]; simp [hw0_1]
          rwa [hq_eN]
      let p : GL (Fin (2 * n + 1)) F := g * q * ω⁻¹
      have hp : p ∈ twoBlockParabolicFin F l (by omega) := by
        rw [mem_twoBlockParabolicFin_iff_map_stdSpan, ← map_toLin'_mul, ← map_toLin'_mul, hmap_ωq]
        change ((stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' g⁻¹.val)).map
          (Matrix.toLin' g.val) = _
        rw [map_toLin'_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
      exact ⟨p * ω, ⟨p, hp, ω, rfl, rfl⟩, q⁻¹, Subgroup.inv_mem _ hq_mem, by dsimp only [p]; group⟩
  · rcases hg1 with ⟨p₁, hp₁, q₁, hq₁, rfl⟩
    rcases hg2 with ⟨_, ⟨p₂, hp₂, _, rfl, rfl⟩, q₂, hq₂, hEq⟩
    change p₂ * ω * q₂ = p₁ * q₁ at hEq
    have hp : (p₂⁻¹ * p₁)⁻¹ ∈ twoBlockParabolicFin F l (by omega) :=
      Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₂) hp₁)
    have hq : (q₂ * q₁⁻¹)⁻¹ ∈ mirabolicSubgroup F (2 * n + 1) :=
      Subgroup.inv_mem _ (Subgroup.mul_mem _ hq₂ (Subgroup.inv_mem _ hq₁))
    have hrel : (p₂⁻¹ * p₁)⁻¹ = (q₂ * q₁⁻¹)⁻¹ * ω := by
      rw [show p₂⁻¹ * p₁ = ω * (q₂ * q₁⁻¹) by
        calc p₂⁻¹ * p₁ = p₂⁻¹ * (p₁ * q₁) * q₁⁻¹ := by group
          _ = p₂⁻¹ * (p₂ * ω * q₂) * q₁⁻¹ := by rw [← hEq]
          _ = ω * (q₂ * q₁⁻¹) := by group, _root_.mul_inv_rev, swapLastUnit_inv]
    have h0 := (mem_twoBlockParabolicFin_iff (by omega)).mp hp ⟨2 * n, by omega⟩ ⟨l - 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
    rw [hrel, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨2 * n, by omega⟩
      (fun k _ hk ↦ by
        rw [(hQ_mem _).mp hq k]; simp [show k.1 ≠ 2 * n from fun h ↦ hk (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h), (hQ_mem _).mp hq ⟨2 * n, by omega⟩] at h0
    simp [ω, swapLastUnit_apply, Equiv.swap_apply_left] at h0

/-- Grassmannian stabilizer $S_{k,a} = \mathrm{Sp}_{2n}(F) \cap w_{k,a}^{-1} P_{k,2n-k} w_{k,a}$. -/
def grassmannStabilizer (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) (a : ℕ) :
    Subgroup (GL (Fin (2 * n)) F) :=
  antiDiagSymplectic F n ⊓ (twoBlockParabolicFin F k (by omega : k ≤ 2 * n)).map
    (MulAut.conj (grassmannRep F n k a)⁻¹).toMonoidHom

/-- Defining formula for `PadicGL.grassmannStabilizer`. -/
lemma grassmannStabilizer_def (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) (a : ℕ) :
    grassmannStabilizer F hk a = antiDiagSymplectic F n ⊓
      (twoBlockParabolicFin F k (by omega : k ≤ 2 * n)).map
        (MulAut.conj (grassmannRep F n k a)⁻¹).toMonoidHom := rfl

@[simp, grind =] lemma mem_grassmannStabilizer_iff {F : Type*} [Field F] {n k : ℕ}
    (hk : k ≤ n) (a : ℕ) {s : GL (Fin (2 * n)) F} :
    s ∈ grassmannStabilizer F hk a ↔ s ∈ antiDiagSymplectic F n ∧
      grassmannRep F n k a * s * (grassmannRep F n k a)⁻¹ ∈
        twoBlockParabolicFin F k (by omega : k ≤ 2 * n) := by
  simp only [grassmannStabilizer, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  exact ⟨fun ⟨hs, p, hp, hpe⟩ ↦
      ⟨hs, (show grassmannRep F n k a * s * (grassmannRep F n k a)⁻¹ = p by
        rw [← hpe]; group) ▸ hp⟩,
    fun ⟨hs, hconj⟩ ↦ ⟨hs, _, hconj, by group⟩⟩

/-- First-cell representative $g_a^1 = \mathrm{diag}(w_{l,a}, 1) \in \mathrm{GL}_{2n+1}(F)$. -/
def oddOrbitRep1 (F : Type*) [Field F] (n l a : ℕ) : GL (Fin (2 * n + 1)) F :=
  embedUpperLeft (2 * n) (grassmannRep F n l a)

/-- Defining formula for `PadicGL.oddOrbitRep1`. -/
lemma oddOrbitRep1_def (F : Type*) [Field F] (n l a : ℕ) :
    oddOrbitRep1 F n l a = embedUpperLeft (2 * n) (grassmannRep F n l a) := rfl

@[simp] theorem oddOrbitRep1_zero (F : Type*) [Field F] (n l : ℕ) :
    oddOrbitRep1 F n l 0 = 1 := by rw [oddOrbitRep1, grassmannRep_zero, map_one]

/-- Fiber vector $v_{i,a} \in F^{2n}$ ($i \in \{1,2,3\}$) for the second-cell orbits. -/
def oddOrbitFiberVec (F : Type*) [Field F] (n l : ℕ) (i : Fin 3) (a : ℕ) : Fin (2 * n) → F :=
  match i.1 with
  | 0 => 0
  | 1 => if h : l - 1 - a < 2 * n then Pi.single ⟨l - 1 - a, h⟩ 1 else 0
  | _ => if h : a < 2 * n then Pi.single (⟨a, h⟩ : Fin (2 * n)).rev 1 else 0

/-- Defining formula for `PadicGL.oddOrbitFiberVec`. -/
lemma oddOrbitFiberVec_def (F : Type*) [Field F] (n l : ℕ) (i : Fin 3) (a : ℕ) :
    oddOrbitFiberVec F n l i a = match i.1 with
      | 0 => 0
      | 1 => if h : l - 1 - a < 2 * n then Pi.single ⟨l - 1 - a, h⟩ 1 else 0
      | _ => if h : a < 2 * n then Pi.single (⟨a, h⟩ : Fin (2 * n)).rev 1 else 0 := rfl

@[simp] lemma oddOrbitFiberVec_zero (F : Type*) [Field F] (n l a : ℕ) :
    oddOrbitFiberVec F n l 0 a = 0 := rfl

lemma oddOrbitFiberVec_one (F : Type*) [Field F] (n l a : ℕ) :
    oddOrbitFiberVec F n l 1 a =
      if h : l - 1 - a < 2 * n then Pi.single ⟨l - 1 - a, h⟩ 1 else 0 := rfl

lemma oddOrbitFiberVec_two (F : Type*) [Field F] (n l a : ℕ) :
    oddOrbitFiberVec F n l 2 a =
      if h : a < 2 * n then Pi.single (⟨a, h⟩ : Fin (2 * n)).rev 1 else 0 := rfl

/-- Second-cell representative $g_{i,a} = \omega u(w_{l-1,a} v_{i,a}) (w_{l-1,a}, 1)$. -/
def oddOrbitRep2 (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) : GL (Fin (2 * n + 1)) F :=
  swapLastUnit F hl (by omega) *
    unipotentLastCol F ((grassmannRep F n (l - 1) a).val.mulVec (oddOrbitFiberVec F n l i a)) *
    embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a)

/-- Defining formula for `PadicGL.oddOrbitRep2`. -/
lemma oddOrbitRep2_def (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) :
    oddOrbitRep2 F hl hln i a = swapLastUnit F hl (by omega) *
      unipotentLastCol F ((grassmannRep F n (l - 1) a).val.mulVec (oddOrbitFiberVec F n l i a)) *
      embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a) := rfl

/-- Stabilizer $H_a^1 = H \cap (g_a^1)^{-1} P g_a^1$ in $\mathrm{Sp}_{2n}(F)$. -/
def oddOrbitStabH1 (F : Type*) [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ) :
    Subgroup (GL (Fin (2 * n + 1)) F) :=
  antiDiagSymplecticOdd F n ⊓ (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)).map
    (MulAut.conj (oddOrbitRep1 F n l a)⁻¹).toMonoidHom

/-- Defining formula for `PadicGL.oddOrbitStabH1`. -/
lemma oddOrbitStabH1_def (F : Type*) [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ) :
    oddOrbitStabH1 F hln a = antiDiagSymplecticOdd F n ⊓
      (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)).map
        (MulAut.conj (oddOrbitRep1 F n l a)⁻¹).toMonoidHom := rfl

/-- Stabilizer $P_a^1 = P \cap g_a^1 H (g_a^1)^{-1}$ in $P_{l,2n+1-l}$. -/
def oddOrbitStabP1 (F : Type*) [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ) :
    Subgroup (GL (Fin (2 * n + 1)) F) :=
  twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ⊓
    (antiDiagSymplecticOdd F n).map (MulAut.conj (oddOrbitRep1 F n l a)).toMonoidHom

/-- Defining formula for `PadicGL.oddOrbitStabP1`. -/
lemma oddOrbitStabP1_def (F : Type*) [Field F] {n l : ℕ} (hln : l ≤ n) (a : ℕ) :
    oddOrbitStabP1 F hln a = twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ⊓
      (antiDiagSymplecticOdd F n).map (MulAut.conj (oddOrbitRep1 F n l a)).toMonoidHom := rfl

/-- Stabilizer $H_{i,a} = H \cap g_{i,a}^{-1} P g_{i,a}$ in $\mathrm{Sp}_{2n}(F)$. -/
def oddOrbitStabH (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) : Subgroup (GL (Fin (2 * n + 1)) F) :=
  antiDiagSymplecticOdd F n ⊓ (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)).map
    (MulAut.conj (oddOrbitRep2 F hl hln i a)⁻¹).toMonoidHom

/-- Defining formula for `PadicGL.oddOrbitStabH`. -/
lemma oddOrbitStabH_def (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) :
    oddOrbitStabH F hl hln i a = antiDiagSymplecticOdd F n ⊓
      (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)).map
        (MulAut.conj (oddOrbitRep2 F hl hln i a)⁻¹).toMonoidHom := rfl

/-- Stabilizer $P_{i,a} = P \cap g_{i,a} H g_{i,a}^{-1}$ in $P_{l,2n+1-l}$. -/
def oddOrbitStabP (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) : Subgroup (GL (Fin (2 * n + 1)) F) :=
  twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ⊓
    (antiDiagSymplecticOdd F n).map (MulAut.conj (oddOrbitRep2 F hl hln i a)).toMonoidHom

/-- Defining formula for `PadicGL.oddOrbitStabP`. -/
lemma oddOrbitStabP_def (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (i : Fin 3) (a : ℕ) :
    oddOrbitStabP F hl hln i a = twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ⊓
      (antiDiagSymplecticOdd F n).map (MulAut.conj (oddOrbitRep2 F hl hln i a)).toMonoidHom := rfl

/-- Index type for the $(P_{l,2n+1-l}, \mathrm{Sp}_{2n})$-double cosets in
$\mathrm{GL}_{2n+1}(F)$. -/
inductive OddOrbitIndex (l : ℕ) : Type
  | cell1 (a : ℕ) (ha : a ≤ l / 2)
  | cell2_1 (a : ℕ) (ha : a ≤ (l - 1) / 2)
  | cell2_2 (a : ℕ) (ha : a ≤ (l - 1) / 2)
  | cell2_3 (a : ℕ) (ha : 2 * a + 1 ≤ l - 1)
  deriving DecidableEq

/-- Representative in $\mathrm{GL}_{2n+1}(F)$ attached to an `OddOrbitIndex l`. -/
def oddOrbitRepOfIndex (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    OddOrbitIndex l → GL (Fin (2 * n + 1)) F
  | .cell1 a _ => oddOrbitRep1 F n l a
  | .cell2_1 a _ => oddOrbitRep2 F hl hln 0 a
  | .cell2_2 a _ => oddOrbitRep2 F hl hln 1 a
  | .cell2_3 a _ => oddOrbitRep2 F hl hln 2 a

@[simp] lemma oddOrbitRepOfIndex_cell1 (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (a : ℕ) (ha : a ≤ l / 2) :
    oddOrbitRepOfIndex F hl hln (.cell1 a ha) = oddOrbitRep1 F n l a := rfl

@[simp] lemma oddOrbitRepOfIndex_cell2_1 (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (a : ℕ) (ha : a ≤ (l - 1) / 2) :
    oddOrbitRepOfIndex F hl hln (.cell2_1 a ha) = oddOrbitRep2 F hl hln 0 a := rfl

@[simp] lemma oddOrbitRepOfIndex_cell2_2 (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (a : ℕ) (ha : a ≤ (l - 1) / 2) :
    oddOrbitRepOfIndex F hl hln (.cell2_2 a ha) = oddOrbitRep2 F hl hln 1 a := rfl

@[simp] lemma oddOrbitRepOfIndex_cell2_3 (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (a : ℕ) (ha : 2 * a + 1 ≤ l - 1) :
    oddOrbitRepOfIndex F hl hln (.cell2_3 a ha) = oddOrbitRep2 F hl hln 2 a := rfl

lemma omega_conj_mirabolic_mem {F : Type*} [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (x : Fin (2 * n) → F) (m : GL (Fin (2 * n)) F) :
    swapLastUnit F hl (by omega) * unipotentLastCol F x * embedUpperLeft (2 * n) m *
        (swapLastUnit F hl (by omega))⁻¹ ∈ twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ↔
      m ∈ twoBlockParabolicFin F (l - 1) (by omega : l - 1 ≤ 2 * n) ∧
        x ∈ stdSpan F (N := 2 * n) (l - 1) := by
  let ω := swapLastUnit F (n := n) (l := l) hl (by omega)
  let q : GL (Fin (2 * n + 1)) F := unipotentLastCol F x * embedUpperLeft (2 * n) m
  let U : Submodule F (Fin (2 * n + 1) → F) :=
    (stdSpan F (N := 2 * n) (l - 1)).map (liftOdd F n) ⊔ (F ∙ Pi.single (Fin.last (2 * n)) 1)
  have hU_mem : ∀ z : Fin (2 * n + 1) → F, z ∈ U ↔
      projOdd F n z ∈ stdSpan F (N := 2 * n) (l - 1) := fun z ↦ by
    simp only [U, Submodule.mem_sup, Submodule.mem_map, Submodule.mem_span_singleton,
      mem_stdSpan_iff, projOdd_apply]
    refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨c, rfl⟩, hEq⟩ i hi ↦ hEq ▸ by
        have hne : (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [i.2, hu i hi, Pi.single_eq_of_ne hne],
      fun hz ↦ ⟨liftOdd F n (projOdd F n z), ⟨projOdd F n z, hz, rfl⟩,
        z (Fin.last (2 * n)) • Pi.single (Fin.last (2 * n)) 1, ⟨_, rfl⟩, funext fun i ↦ by
          by_cases hi : i.1 < 2 * n
          · have hne : i ≠ Fin.last (2 * n) := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hi, Pi.single_eq_of_ne hne]
          · rw [show i = Fin.last (2 * n) from Fin.ext (by simp; omega)]; simp⟩⟩
  have hq_lift : ∀ u : Fin (2 * n) → F,
      q.val.mulVec (liftOdd F n u) = liftOdd F n (m.val.mulVec u) :=
    fun u ↦ funext fun i ↦ by
      simp only [q, Units.val_mul, ← Matrix.mulVec_mulVec, liftOdd_embedUpperLeft,
        unipotentLastCol_mulVec]; split_ifs <;> simp
  have hq_last : q.val.mulVec (Pi.single (Fin.last (2 * n)) 1) =
      liftOdd F n x + Pi.single (Fin.last (2 * n)) 1 := funext fun i ↦ by
    simp only [q, Units.val_mul, ← Matrix.mulVec_mulVec, unipotentLastCol_mulVec,
      embedUpperLeft_mulVec, Pi.add_apply]
    by_cases hi : i.1 < 2 * n
    · simp [hi, Matrix.mulVec, dotProduct, Fin.castSucc_ne_last,
        Pi.single_eq_of_ne (show i ≠ Fin.last (2 * n) from fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega)]
    · rw [show i = Fin.last (2 * n) from Fin.ext (by simp; omega)]; simp
  have hconj_iff : ω * q * ω⁻¹ ∈ twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) ↔
      U.map (Matrix.toLin' q.val) ≤ U := by
    rw [mem_twoBlockParabolicFin_iff_map_stdSpan, ← map_toLin'_mul, ← map_toLin'_mul,
      stdSpan_map_swapLastUnit hl (by omega)]
    change (U.map (Matrix.toLin' q.val)).map (Matrix.toLin' ω.val) = _ ↔ _
    constructor
    · intro h1; have h2 := congrArg (Submodule.map (Matrix.toLin' ω⁻¹.val)) h1
      rw [map_toLin'_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id,
        stdSpan_map_swapLastUnit hl (by omega)] at h2; exact h2.le
    · intro hle
      rw [Submodule.eq_of_le_of_finrank_eq hle (glToLinEquiv_finrank_map q U)]; dsimp only [U]
      rw [← stdSpan_map_swapLastUnit (F := F) (n := n) (l := l) hl (by omega), map_toLin'_mul,
        mul_inv_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  rw [show ω * unipotentLastCol F x * embedUpperLeft (2 * n) m * ω⁻¹ = ω * q * ω⁻¹ by
    simp [q, mul_assoc], hconj_iff, mem_twoBlockParabolicFin_iff_map_stdSpan]
  have hproj_last : projOdd F n (liftOdd F n x + Pi.single (Fin.last (2 * n)) 1) = x :=
    funext fun i ↦ by
      simp [i.2, Pi.single_eq_of_ne (show (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≠
        Fin.last (2 * n) from fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
  refine ⟨fun hle ↦ ⟨Submodule.eq_of_le_of_finrank_eq ?_ (glToLinEquiv_finrank_map m _), ?_⟩,
    fun ⟨hm, hx⟩ ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := hle (Submodule.mem_map_of_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu)))
    rwa [Matrix.toLin'_apply, hq_lift, hU_mem, projOdd_liftOdd] at h1
  · have h1 := hle (Submodule.mem_map_of_mem (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)))
    rwa [Matrix.toLin'_apply, hq_last, hU_mem, hproj_last] at h1
  · rw [Submodule.map_sup]; refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [Matrix.toLin'_apply, hq_lift, hU_mem, projOdd_liftOdd]
      exact hm ▸ Submodule.mem_map_of_mem hu
    · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem,
        Matrix.toLin'_apply, hq_last, hU_mem, hproj_last]; exact hx

end StabilizerSubgroups

/-! ### Section 2: Stabilizer fiber transitivity and second-cell criterion -/

section StabilizerFiber

private lemma exists_stabilizer_extend_line {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (u w : Fin (2 * n) → F)
    (hu : u ∉ grassmannModelSubspace F n k a) (hw : w ∉ grassmannModelSubspace F n k a)
    (eV : grassmannModelSubspace F n k a →ₗ[F] grassmannModelSubspace F n k a)
    (heV_inj : Function.Injective eV)
    (heV_B : ∀ x y : grassmannModelSubspace F n k a,
      symplecticBilinForm F n (eV x).1 (eV y).1 = symplecticBilinForm F n x.1 y.1)
    (heV_uw : ∀ x : grassmannModelSubspace F n k a,
      symplecticBilinForm F n (eV x).1 w = symplecticBilinForm F n x.1 u) :
    ∃ s ∈ grassmannStabilizer F hk a, s.val.mulVec u = w := by
  let V := grassmannModelSubspace F n k a
  let B := symplecticBilinForm F n
  have hB_alt : B.IsAlt := symplecticBilinForm_isAlt F n
  have hS_iff : ∀ h : GL (Fin (2 * n)) F, h ∈ grassmannStabilizer F hk a ↔
      h ∈ antiDiagSymplectic F n ∧ V.map (Matrix.toLin' h.val) = V := fun h ↦ by
    rw [mem_grassmannStabilizer_iff, mem_twoBlockParabolicFin_iff_map_stdSpan]
    refine and_congr_right fun _ ↦ ?_
    let wr := grassmannRep F n k a
    have hV_eq : V = (stdSpan F (N := 2 * n) k).map (Matrix.toLin' wr⁻¹.val) :=
      grassmannModelSubspace_def F n k a
    rw [hV_eq, map_toLin'_mul]; refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have h2 := congrArg (Submodule.map (Matrix.toLin' wr⁻¹.val)) h1
      rw [map_toLin'_mul, show wr⁻¹ * (wr * h * wr⁻¹) = h * wr⁻¹ by group] at h2; exact h2
    · have h2 := congrArg (Submodule.map (Matrix.toLin' wr.val)) h1
      rw [map_toLin'_mul, map_toLin'_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one,
        Submodule.map_id, show wr * (h * wr⁻¹) = wr * h * wr⁻¹ by group] at h2; exact h2
  have hdisj : Disjoint V (F ∙ u) := Submodule.disjoint_span_singleton.mpr fun h ↦ absurd h hu
  have hdisjW : Disjoint V (F ∙ w) := Submodule.disjoint_span_singleton.mpr fun h ↦ absurd h hw
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ V.zero_mem)
  have hw0 : w ≠ 0 := fun h ↦ hw (h ▸ V.zero_mem)
  let eL : (F ∙ u) ≃ₗ[F] (F ∙ w) := (LinearEquiv.toSpanNonzeroSingleton F _ u hu0).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton F _ w hw0)
  have heL_u : (eL ⟨u, Submodule.mem_span_singleton_self u⟩).1 = w := by
    dsimp only [eL, LinearEquiv.trans_apply]
    rw [show (LinearEquiv.toSpanNonzeroSingleton F _ u hu0).symm
      ⟨u, Submodule.mem_span_singleton_self u⟩ = 1 from
        (LinearEquiv.toSpanNonzeroSingleton F _ u hu0).injective <| Subtype.ext (by simp)]; simp
  let eProdMap : (V × (F ∙ u)) →ₗ[F] ↥(V ⊔ (F ∙ u)) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  have heProd_bij : Function.Bijective eProdMap := ⟨fun p₁ p₂ hEq ↦ by
      have h0 : p₁.1.1 - p₂.1.1 = p₂.2.1 - p₁.2.1 := by
        have := congrArg Subtype.val hEq; dsimp [eProdMap] at this
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm p₂.2.1, this, add_comm])
      have hm : p₁.1.1 - p₂.1.1 ∈ V ⊓ (F ∙ u) :=
        ⟨V.sub_mem p₁.1.2 p₂.1.2, h0 ▸ (F ∙ u).sub_mem p₂.2.2 p₁.2.2⟩
      rw [hdisj.eq_bot] at hm; exact Prod.ext (Subtype.ext (sub_eq_zero.mp hm))
        (Subtype.ext (sub_eq_zero.mp (h0.symm.trans hm)).symm),
    fun ⟨z, hz⟩ ↦ by
      rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩; exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  let eProd : (V × (F ∙ u)) ≃ₗ[F] ↥(V ⊔ (F ∙ u)) := LinearEquiv.ofBijective eProdMap heProd_bij
  let f : ↥(V ⊔ (F ∙ u)) →ₗ[F] (Fin (2 * n) → F) :=
    ((V.subtype.comp eV).coprod ((F ∙ w).subtype.comp eL.toLinearMap)).comp eProd.symm.toLinearMap
  have hf_apply : ∀ (x : V) (y : F ∙ u),
      f ⟨x.1 + y.1, Submodule.add_mem_sup x.2 y.2⟩ = (eV x).1 + (eL y).1 := fun x y ↦ by
    have h1 : eProd.symm ⟨x.1 + y.1, Submodule.add_mem_sup x.2 y.2⟩ = (x, y) :=
      eProd.injective (by simp [eProd, eProdMap])
    simp [f, h1]
  have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun z hz ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := eProd.surjective z
    have h0 : (eV x).1 + (eL y).1 = 0 := by
      simpa [eProd, eProdMap, hf_apply] using LinearMap.mem_ker.mp hz
    have hV0 : (eV x).1 ∈ V ⊓ (F ∙ w) := ⟨(eV x).2, by
      rw [show (eV x).1 = -(eL y).1 from eq_neg_of_add_eq_zero_left h0]
      exact (F ∙ w).neg_mem (eL y).2⟩
    rw [hdisjW.eq_bot] at hV0
    have hx0 : x = 0 := heV_inj (by rw [map_zero]; exact Subtype.ext hV0)
    have hy0 : y = 0 := eL.injective (by
      rw [map_zero]; exact Subtype.ext (by change (eL y).1 = 0; rwa [hV0, zero_add] at h0))
    subst hx0; subst hy0; simp
  have hf_B : ∀ z₁ z₂ : ↥(V ⊔ (F ∙ u)), B (f z₁) (f z₂) = B z₁.1 z₂.1 := fun z₁ z₂ ↦ by
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := eProd.surjective z₁; obtain ⟨⟨x₂, y₂⟩, rfl⟩ := eProd.surjective z₂
    rcases Submodule.mem_span_singleton.mp y₁.2 with ⟨c₁, hc₁⟩
    rcases Submodule.mem_span_singleton.mp y₂.2 with ⟨c₂, hc₂⟩
    have hL1 : (eL y₁).1 = c₁ • w := by
      rw [show y₁ = c₁ • ⟨u, Submodule.mem_span_singleton_self u⟩ from Subtype.ext hc₁.symm,
        map_smul]; simp [heL_u]
    have hL2 : (eL y₂).1 = c₂ • w := by
      rw [show y₂ = c₂ • ⟨u, Submodule.mem_span_singleton_self u⟩ from Subtype.ext hc₂.symm,
        map_smul]; simp [heL_u]
    change B (f ⟨x₁.1 + y₁.1, _⟩) (f ⟨x₂.1 + y₂.1, _⟩) = B (x₁.1 + y₁.1) (x₂.1 + y₂.1)
    rw [hf_apply, hf_apply, hL1, hL2, ← hc₁, ← hc₂]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hB_alt w, hB_alt u, smul_zero, add_zero]
    rw [← hB_alt.neg_eq (eV x₂).1 w, ← hB_alt.neg_eq x₂.1 u]
    change symplecticBilinForm F n (eV x₁).1 (eV x₂).1 +
        c₁ • -symplecticBilinForm F n (eV x₂).1 w + c₂ • symplecticBilinForm F n (eV x₁).1 w =
      symplecticBilinForm F n x₁.1 x₂.1 +
        c₁ • -symplecticBilinForm F n x₂.1 u + c₂ • symplecticBilinForm F n x₁.1 u
    rw [heV_B, heV_uw, heV_uw]
  obtain ⟨s, hsSp, hs_eq⟩ := exists_antiDiagSymplectic_extend F f hf_inj hf_B
  have hsV : V.map (Matrix.toLin' s.val) = V := Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, hx, rfl⟩
    have h2 := hs_eq ⟨(⟨x, hx⟩ : V).1 + (0 : F ∙ u).1, Submodule.add_mem_sup hx (0 : F ∙ u).2⟩
    rw [hf_apply ⟨x, hx⟩ 0] at h2; have h1 : s.val.mulVec x = (eV ⟨x, hx⟩).1 := by simpa using h2
    change s.val.mulVec x ∈ V; rw [h1]; exact (eV ⟨x, hx⟩).2) (glToLinEquiv_finrank_map s V)
  refine ⟨s, (hS_iff s).mpr ⟨hsSp, hsV⟩, ?_⟩
  have h2 := hs_eq ⟨(0 : V).1 + (⟨u, Submodule.mem_span_singleton_self u⟩ : F ∙ u).1,
    Submodule.add_mem_sup (0 : V).2 (Submodule.mem_span_singleton_self u)⟩
  rw [hf_apply 0 ⟨u, Submodule.mem_span_singleton_self u⟩, heL_u] at h2; simpa using h2

/-- Orbit classification of the stabilizer $S_{l-1,a}$ on the quotient space $F^{2n} / V_{l-1,a}$
into the three fiber representatives $v_{1,a}, v_{2,a}, v_{3,a}$. -/
theorem exists_stabilizer_orbit_fiber {F : Type*} [Field F] {n l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (a : ℕ) (ha : 2 * a ≤ l - 1) (v : Fin (2 * n) → F) :
    let k := l - 1; let V := grassmannModelSubspace F n k a
    let R := V ⊓ (symplecticBilinForm F n).orthogonal V
    let S := grassmannStabilizer F (by omega : k ≤ n) a
    (v ∈ V → ∃ s ∈ S, s.val.mulVec v - oddOrbitFiberVec F n l 0 a ∈ V) ∧
    (v ∉ V → (∀ r ∈ R, symplecticBilinForm F n r v = 0) →
      ∃ s ∈ S, s.val.mulVec v - oddOrbitFiberVec F n l 1 a ∈ V) ∧
    (v ∉ V → (∃ r ∈ R, symplecticBilinForm F n r v ≠ 0) → 2 * a + 1 ≤ k ∧
      ∃ s ∈ S, s.val.mulVec v - oddOrbitFiberVec F n l 2 a ∈ V) := by
  intro k V R S; let B := symplecticBilinForm F n
  have hB_alt : B.IsAlt := symplecticBilinForm_isAlt F n
  have hB_single : ∀ (i : Fin (2 * n)) (u : Fin (2 * n) → F),
      B (Pi.single i 1) u = (if i.1 < n then (1 : F) else -1) * u i.rev := fun i u ↦ by
    rw [symplecticBilinForm_apply, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single i.rev (fun j _ hj ↦ by
        rw [antiDiagJ_apply]; simp [show i.1 + j.1 ≠ 2 * n - 1 from fun h ↦ hj (Fin.ext (by
          simp [Fin.val_rev]; omega))]) (fun h ↦ absurd (Finset.mem_univ _) h), antiDiagJ_apply]
    simp [Fin.val_rev, show i.1 + (2 * n - (i.1 + 1)) = 2 * n - 1 by omega]
  have hS_map : ∀ s ∈ S, V.map (Matrix.toLin' s.val) = V := fun s hs ↦ by
    obtain ⟨_, hws⟩ := (mem_grassmannStabilizer_iff (by omega) a).mp hs
    have h1 := (mem_twoBlockParabolicFin_iff_map_stdSpan (by omega) _).mp hws
    let wr := grassmannRep F n k a
    have hV_eq : V = (stdSpan F (N := 2 * n) k).map (Matrix.toLin' wr⁻¹.val) :=
      grassmannModelSubspace_def F n k a
    rw [hV_eq, map_toLin'_mul]; have h2 := congrArg (Submodule.map (Matrix.toLin' wr⁻¹.val)) h1
    rw [map_toLin'_mul, show wr⁻¹ * (wr * s * wr⁻¹) = s * wr⁻¹ by group] at h2; exact h2
  let projR : (Fin (2 * n) → F) →ₗ[F] R :=
    { toFun := fun x ↦ ⟨fun i ↦ if a ≤ i.1 ∧ i.1 < k - a then x i else 0,
        (mem_radical_grassmannModel_iff (by omega) ha _).mpr fun i hi ↦ by
          split_ifs with h <;> first | rfl | omega⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp }
  let projH : (Fin (2 * n) → F) →ₗ[F] (Fin (2 * n) → F) :=
    { toFun := fun x i ↦ if i.1 < a ∨ 2 * n - a ≤ i.1 then x i else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }
  have hV_split : ∀ x ∈ V, x = projH x + (projR x).1 := fun x hx ↦ funext fun i ↦ by
    dsimp only [projH, projR, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp
    · rw [(mem_grassmannModelSubspace_iff (by omega) ha x).mp hx i (by omega) (by omega)]; simp
  have hprojH_V : ∀ x, projH x ∈ V := fun x ↦
    (mem_grassmannModelSubspace_iff (by omega) ha _).mpr fun i hi1 hi2 ↦ by
      dsimp only [projH, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h <;> first | rfl | omega
  have hV_nondeg_proj : ∀ u : Fin (2 * n) → F, ∃ uH ∈ V,
      ∀ x ∈ V, B x (u - uH) = B (projR x).1 u := fun u ↦ by
    let uH : Fin (2 * n) → F := fun i ↦ if i.1 < a then -B (Pi.single i.rev 1) u
      else if 2 * n - a ≤ i.1 then B (Pi.single i.rev 1) u else 0
    have huH_V : uH ∈ V := (mem_grassmannModelSubspace_iff (by omega) ha uH).mpr fun i hi1 hi2 ↦ by
      dsimp only [uH]; split_ifs with h1 h2 <;> first | rfl | omega
    have hBuH : ∀ i : Fin (2 * n), i.1 < a ∨ 2 * n - a ≤ i.1 →
        B (Pi.single i 1) uH = B (Pi.single i 1) u := fun i hi ↦ by
      rw [hB_single]; dsimp only [uH]
      have hrev : i.rev.1 = 2 * n - (i.1 + 1) := Fin.val_rev i; have hlt : i.1 < 2 * n := i.2
      have h_a : a ≤ n := by omega
      split_ifs with h1 h2 h3 h4 h5 <;> first | omega | simp
    refine ⟨uH, huH_V, fun x hx ↦ ?_⟩
    have hpH : projH x = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ i.1 < a ∨ 2 * n - a ≤ i.1),
        x i • Pi.single i 1 := by
      ext i; rw [Finset.sum_apply]; dsimp only [projH, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : i.1 < a ∨ 2 * n - a ≤ i.1
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h)]; simp
      · simp only [hi, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun j hj ↦ by
          simp [show i ≠ j from fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)]
    have h1 : B (projH x) (u - uH) = 0 := by
      rw [hpH, map_sum, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun i hi ↦ by
        rw [map_smul, LinearMap.smul_apply, map_sub, hBuH i (Finset.mem_filter.mp hi).2,
          sub_self, smul_zero]
    have h2 : B (projR x).1 uH = 0 :=
      hB_alt.isRefl uH _ (LinearMap.BilinForm.mem_orthogonal_iff.mp (projR x).2.2 uH huH_V)
    conv_lhs => rw [hV_split x hx]
    rw [map_add, LinearMap.add_apply, h1, zero_add, map_sub, h2, sub_zero]
  refine ⟨fun hv ↦ ⟨1, Subgroup.one_mem _, by simpa using hv⟩,
    fun hv hRv ↦ ?_, fun hv ⟨r0, hr0, hr0_ne⟩ ↦ ?_⟩
  · obtain ⟨vH, hvH_V, hvH_B⟩ := hV_nondeg_proj v
    let v' := v - vH; let v2 := oddOrbitFiberVec F n l 1 a
    have hv'_nV : v' ∉ V := fun h ↦ hv (by simpa [v'] using V.add_mem h hvH_V)
    have hv2_eq : v2 = Pi.single (⟨k - a, by omega⟩ : Fin (2 * n)) 1 := by
      simp [v2, oddOrbitFiberVec_one, show l - 1 - a < 2 * n by omega]; rfl
    have hv2_nV : v2 ∉ V := fun h ↦ by
      have h0 := (mem_grassmannModelSubspace_iff (by omega) ha v2).mp h ⟨k - a, by omega⟩ le_rfl
        (by dsimp; omega); rw [hv2_eq] at h0; simp at h0
    have hv2_orth : ∀ x ∈ V, B x v2 = 0 := fun x hx ↦ by
      rw [← hB_alt.neg_eq v2 x, hv2_eq, hB_single, neg_eq_zero, mul_eq_zero]; right
      exact (mem_grassmannModelSubspace_iff (by omega) ha x).mp hx _
        (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
    obtain ⟨s, hsS, hsu⟩ := exists_stabilizer_extend_line (by omega) v' v2 hv'_nV hv2_nV
      LinearMap.id Function.injective_id (fun _ _ ↦ rfl)
      (fun x ↦ (hv2_orth x.1 x.2).trans ((hvH_B x.1 x.2).trans (hRv _ (projR x.1).2)).symm)
    refine ⟨s, hsS, ?_⟩
    rw [show s.val.mulVec v - v2 = s.val.mulVec vH by rw [← hsu, ← Matrix.mulVec_sub]; simp [v']]
    exact hS_map s hsS ▸ Submodule.mem_map_of_mem hvH_V
  · have hk_pos : 2 * a + 1 ≤ k := by
      by_contra hlt
      exact hr0_ne (by simp [show r0 = 0 from funext fun i ↦
        (mem_radical_grassmannModel_iff (by omega) ha r0).mp hr0 i (by omega)])
    obtain ⟨vH, hvH_V, hvH_B⟩ := hV_nondeg_proj v
    let v' := v - vH; let v3 := oddOrbitFiberVec F n l 2 a
    have hv'_nV : v' ∉ V := fun h ↦ hv (by simpa [v'] using V.add_mem h hvH_V)
    have hv3_eq : v3 = Pi.single (⟨a, by omega⟩ : Fin (2 * n)).rev 1 := by
      simp [v3, oddOrbitFiberVec_two, show a < 2 * n by omega]
    have hv3_nV : v3 ∉ V := fun h ↦ by
      have h0 := (mem_grassmannModelSubspace_iff (by omega) ha v3).mp h (⟨a, by omega⟩ : Fin _).rev
        (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega); rw [hv3_eq] at h0; simp at h0
    have hBv3 : ∀ x ∈ V, B x v3 = (projR x).1 ⟨a, by omega⟩ := fun x hx ↦ by
      have hnot : ¬ (⟨a, by omega⟩ : Fin (2 * n)).rev.1 < n := by simp [Fin.val_rev]; omega
      rw [← hB_alt.neg_eq v3 x, hv3_eq, hB_single, Fin.rev_rev]; simp only [hnot, ↓reduceIte]
      simp [projR, show a ≤ a ∧ a < k - a by omega]
    have hpr_id : ∀ r : R, projR r.1 = r := fun r ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only [projR, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hi
      · rfl
      · exact ((mem_radical_grassmannModel_iff (by omega) ha r.1).mp r.2 i (by omega)).symm
    let r1 : R := (B r0 v)⁻¹ • ⟨r0, hr0⟩
    let ea : R := ⟨Pi.single ⟨a, by omega⟩ 1, (mem_radical_grassmannModel_iff (by omega) ha _).mpr
      fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1⟩
    let φ' : R →ₗ[F] F :=
      { toFun := fun r ↦ B r.1 v', map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    let φ3 : R →ₗ[F] F :=
      { toFun := fun r ↦ B r.1 v3, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hφ'1 : φ' r1 = 1 := by
      change B r1.1 v' = 1; rw [hvH_B r1.1 r1.2.1, hpr_id r1]
      change B ((B r0 v)⁻¹ • r0) v = 1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hr0_ne]
    have hφ31 : φ3 ea = 1 := by
      change B ea.1 v3 = 1; rw [hBv3 ea.1 ea.2.1]; simp [projR, ea, show a < k - a by omega]
    have hdim_ker : finrank F (LinearMap.ker φ') = finrank F (LinearMap.ker φ3) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ'
      have h2 := LinearMap.finrank_range_add_finrank_ker φ3
      have hr' : LinearMap.range φ' = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • r1, by simp [hφ'1]⟩
      have hr3 : LinearMap.range φ3 = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • ea, by simp [hφ31]⟩
      rw [hr', finrank_top] at h1; rw [hr3, finrank_top] at h2; omega
    let eK : LinearMap.ker φ' ≃ₗ[F] LinearMap.ker φ3 := LinearEquiv.ofFinrankEq _ _ hdim_ker
    let pK : R →ₗ[F] LinearMap.ker φ' :=
      { toFun := fun r ↦ ⟨r - φ' r • r1, by simp [LinearMap.mem_ker, hφ'1]⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sub, mul_smul]) }
    let eR : R →ₗ[F] R := (LinearMap.ker φ3).subtype.comp (eK.toLinearMap.comp pK) +
      (LinearMap.toSpanSingleton F R ea).comp φ'
    have hφ3_eR : ∀ r : R, φ3 (eR r) = φ' r := fun r ↦ by simp [eR, hφ31]
    have heR_inj : Function.Injective eR := fun r₁ r₂ hEq ↦ by
      have hφ : φ' r₁ = φ' r₂ := by rw [← hφ3_eR r₁, ← hφ3_eR r₂, hEq]
      have hK : (eK (pK r₁)).1 = (eK (pK r₂)).1 := by
        simpa [eR, hφ] using congrArg (fun z ↦ z - φ' r₁ • ea) hEq
      have hp' := congrArg Subtype.val (eK.injective (Subtype.ext hK))
      dsimp [pK] at hp'; rw [hφ] at hp'; exact sub_left_inj.mp hp'
    let eV : V →ₗ[F] V :=
      { toFun := fun x ↦ ⟨projH x.1 + (eR (projR x.1)).1,
          V.add_mem (hprojH_V x.1) (eR (projR x.1)).2.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
    have heV_inj : Function.Injective eV := fun x₁ x₂ hEq ↦ Subtype.ext <| by
      have hvEq : projH x₁.1 + (eR (projR x₁.1)).1 = projH x₂.1 + (eR (projR x₂.1)).1 :=
        congrArg Subtype.val hEq
      have hpH : projH x₁.1 = projH x₂.1 := funext fun i ↦ by
        have hi := congrFun hvEq i; dsimp only [projH, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply] at hi ⊢
        split_ifs with h1
        · have hz1 := (mem_radical_grassmannModel_iff (by omega) ha _).mp
            (eR (projR x₁.1)).2 i (by omega)
          have hz2 := (mem_radical_grassmannModel_iff (by omega) ha _).mp
            (eR (projR x₂.1)).2 i (by omega)
          simp only [h1, ↓reduceIte, hz1, hz2, add_zero] at hi; exact hi
        · rfl
      have hpR : projR x₁.1 = projR x₂.1 := heR_inj (Subtype.ext (add_left_cancel (hpH ▸ hvEq)))
      rw [hV_split x₁.1 x₁.2, hV_split x₂.1 x₂.2, hpH, hpR]
    have heV_B : ∀ x y : V, B (eV x).1 (eV y).1 = B x.1 y.1 := fun x y ↦ by
      have h1 : ∀ z : V, ∀ r : R, B z.1 r.1 = 0 := fun z r ↦
        LinearMap.BilinForm.mem_orthogonal_iff.mp r.2.2 z.1 z.2
      have h2 : ∀ z : V, ∀ r : R, B r.1 z.1 = 0 := fun z r ↦ hB_alt.isRefl _ _ (h1 z r)
      conv_rhs => rw [hV_split x.1 x.2, hV_split y.1 y.2]
      dsimp only [eV, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, LinearMap.add_apply, h1 ⟨projH x.1, hprojH_V x.1⟩,
        h2 ⟨projH y.1, hprojH_V y.1⟩, h1 ⟨(eR (projR x.1)).1, (eR (projR x.1)).2.1⟩,
        h1 ⟨(projR x.1).1, (projR x.1).2.1⟩, add_zero]
    have heV_uw : ∀ x : V, B (eV x).1 v3 = B x.1 v' := fun x ↦ by
      have hpr_eV : projR (eV x).1 = eR (projR x.1) := Subtype.ext <| funext fun i ↦ by
        dsimp only [eV, projR, projH, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
        split_ifs with h1 h2
        · omega
        · simp
        · exact ((mem_radical_grassmannModel_iff (by omega) ha _).mp
            (eR (projR x.1)).2 i (by omega)).symm
      have hBv3_eV : B (eV x).1 v3 = φ3 (eR (projR x.1)) := by
        change B (eV x).1 v3 = B (eR (projR x.1)).1 v3
        rw [hBv3 (eV x).1 (eV x).2, hBv3 (eR (projR x.1)).1 (eR (projR x.1)).2.1, hpr_eV, hpr_id]
      have hBv'_x : B x.1 v' = φ' (projR x.1) := by
        change B x.1 (v - vH) = B (projR x.1).1 (v - vH)
        rw [hvH_B x.1 x.2, map_sub, hB_alt.isRefl vH _
          (LinearMap.BilinForm.mem_orthogonal_iff.mp (projR x.1).2.2 vH hvH_V), sub_zero]
      rw [hBv3_eV, hBv'_x, hφ3_eR]
    obtain ⟨s, hsS, hsu⟩ := exists_stabilizer_extend_line (by omega) v' v3 hv'_nV hv3_nV eV
      heV_inj heV_B heV_uw
    refine ⟨hk_pos, s, hsS, ?_⟩
    rw [show s.val.mulVec v - v3 = s.val.mulVec vH by rw [← hsu, ← Matrix.mulVec_sub]; simp [v']]
    exact hS_map s hsS ▸ Submodule.mem_map_of_mem hvH_V

end StabilizerFiber

/-! ### Section 3: Closed-orbit stabilizer Levi projections -/

section ClosedOrbitLevi

private lemma reindexGL_val {F : Type*} [CommRing F] {m k : ℕ} (h : m = k)
    (g : GL (Fin m) F) (i j : Fin k) :
    ((Equiv.reindexGL (finCongr h) F) g).val i j =
      g.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply]; congr 1

private lemma sum_mul_antiDiagJ {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) F) (i k : Fin (2 * n)) :
    (∑ m : Fin (2 * n), M m i * antiDiagJ F n m k) =
      M k.rev i * (if k.rev.1 < n then 1 else -1) := by
  rw [Finset.sum_eq_single k.rev
    (fun m _ hmk ↦ by
      rw [antiDiagJ_apply]; simp [show m.1 + k.1 ≠ 2 * n - 1 by
        intro h0; apply hmk; ext; simp [Fin.val_rev]; omega])
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  rw [antiDiagJ_apply]; simp [Fin.val_rev, show 2 * n - (k.1 + 1) + k.1 = 2 * n - 1 by omega]

private lemma sum_split_two_mul {F : Type*} [AddCommMonoid F] {n : ℕ} (f : Fin (2 * n) → F) :
    (∑ k : Fin (2 * n), f k) =
      (∑ r : Fin n, f ⟨r.1, by omega⟩) + (∑ r : Fin n, f ⟨n + r.1, by omega⟩) := by
  have h0 : ∑ k : Fin (2 * n), f k = ∑ k : Fin (n + n), f ⟨k.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega : 2 * n = n + n)) _ _ fun _ ↦ rfl
  rw [h0, Fin.sum_univ_add]; rfl

private lemma embedBlockDiag_antiDiagInvTranspose_mem_sp (F : Type*) [Field F] {n : ℕ}
    (g : GL (Fin n) F) :
    (Equiv.reindexGL (finCongr (by omega : n + n = 2 * n)) F)
        (embedBlockDiag n n (g, antiDiagInvTranspose g)) ∈
      antiDiagSymplectic F n := by
  rw [mem_antiDiagSymplectic_iff]; ext i j
  let h := (Equiv.reindexGL (finCongr (by omega : n + n = 2 * n)) F)
    (embedBlockDiag n n (g, antiDiagInvTranspose g))
  have hh : ∀ a b : Fin (2 * n), h.val a b =
      if ha : a.1 < n then if hb : b.1 < n then g.val ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
      else if hb : b.1 < n then 0
      else g.inv (⟨b.1 - n, by omega⟩ : Fin n).rev (⟨a.1 - n, by omega⟩ : Fin n).rev := fun a b ↦ by
    rw [reindexGL_val, embedBlockDiag_apply]
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;> simp [ha, hb]
  change (h.valᵀ * antiDiagJ F n * h.val) i j = antiDiagJ F n i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul_antiDiagJ]; rw [sum_split_two_mul]
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · rw [antiDiagJ_apply]; simp only [hi, show i.1 + j.1 ≠ 2 * n - 1 by omega, ↓reduceIte]
    rw [Finset.sum_eq_zero fun r _ ↦ by
        rw [hh _ i]; simp only [show ¬ (⟨r.1, by omega⟩ : Fin (2 * n)).rev.1 < n by
          simp [Fin.val_rev]; omega, hi, ↓reduceDIte, zero_mul],
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hh _ j]; simp only [show ¬ n + r.1 < n by omega, hj, ↓reduceDIte, mul_zero], add_zero]
  · rw [Finset.sum_eq_zero fun r _ ↦ by rw [hh _ j]; simp only [r.2, hj, ↓reduceDIte, mul_zero],
      zero_add]
    have hsum : ∑ r : Fin n, h.val (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev i *
          (if (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev.1 < n then 1 else -1) *
          h.val ⟨n + r.1, by omega⟩ j =
        ∑ r : Fin n, g.inv (⟨j.1 - n, by omega⟩ : Fin n).rev r.rev * g.val r.rev ⟨i.1, hi⟩ :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hr1 : (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev.1 < n := by simp [Fin.val_rev]; omega
        have hreq : (⟨(⟨n + r.1, by omega⟩ : Fin (2 * n)).rev.1, hr1⟩ : Fin n) = r.rev := by
          ext; simp [Fin.val_rev]; omega
        have hrsub : (⟨n + r.1 - n, by omega⟩ : Fin n) = r :=
          Fin.ext (Nat.add_sub_cancel_left n r.1)
        rw [hh _ i, hh _ j]; simp only [hr1, show ¬ n + r.1 < n by omega, hi, hj, ↓reduceDIte,
          ↓reduceIte, hreq, hrsub, mul_one]; exact mul_comm _ _
    rw [hsum, show (∑ r : Fin n, g.inv (⟨j.1 - n, by omega⟩ : Fin n).rev r.rev *
        g.val r.rev ⟨i.1, hi⟩) =
        ∑ r : Fin n, g.inv (⟨j.1 - n, by omega⟩ : Fin n).rev r * g.val r ⟨i.1, hi⟩ from
      Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl, ← Matrix.mul_apply, g.inv_val,
      Matrix.one_apply, antiDiagJ_apply]
    have hiff : (⟨j.1 - n, by omega⟩ : Fin n).rev = ⟨i.1, hi⟩ ↔ i.1 + j.1 = 2 * n - 1 := by
      rw [Fin.ext_iff, Fin.val_rev]; dsimp; omega
    by_cases hij : i.1 + j.1 = 2 * n - 1
    · simp [hi, hij, hiff.mpr hij]
    · simp [hi, hij, show (⟨j.1 - n, by omega⟩ : Fin n).rev ≠ ⟨i.1, hi⟩ from mt hiff.mp hij]
  · rw [show (∑ r : Fin n, h.val (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev i *
        (if (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev.1 < n then 1 else -1) *
        h.val ⟨n + r.1, by omega⟩ j) = 0 from Finset.sum_eq_zero fun r _ ↦ by
        rw [hh _ j]; simp only [show ¬ n + r.1 < n by omega, hj, ↓reduceDIte, mul_zero], add_zero]
    have hsum : ∑ r : Fin n, h.val (⟨r.1, by omega⟩ : Fin (2 * n)).rev i *
          (if (⟨r.1, by omega⟩ : Fin (2 * n)).rev.1 < n then 1 else -1) *
          h.val ⟨r.1, by omega⟩ j =
        -(∑ r : Fin n, g.inv (⟨i.1 - n, by omega⟩ : Fin n).rev r * g.val r ⟨j.1, hj⟩) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr1 : ¬ (⟨r.1, by omega⟩ : Fin (2 * n)).rev.1 < n := by simp [Fin.val_rev]; omega
      have hreq : (⟨(⟨r.1, by omega⟩ : Fin (2 * n)).rev.1 - n, by omega⟩ : Fin n).rev = r := by
        ext; simp [Fin.val_rev]; omega
      rw [hh _ i, hh _ j]
      simp only [hr1, r.2, hi, hj, ↓reduceDIte, ↓reduceIte, mul_neg, mul_one, neg_mul, hreq]
    rw [hsum, ← Matrix.mul_apply, g.inv_val, Matrix.one_apply, antiDiagJ_apply]
    have hiff : (⟨i.1 - n, by omega⟩ : Fin n).rev = ⟨j.1, hj⟩ ↔ i.1 + j.1 = 2 * n - 1 := by
      rw [Fin.ext_iff, Fin.val_rev]; dsimp; omega
    by_cases hij : i.1 + j.1 = 2 * n - 1
    · simp [hi, hij, hiff.mpr hij]
    · simp [hi, hij, show (⟨i.1 - n, by omega⟩ : Fin n).rev ≠ ⟨j.1, hj⟩ from mt hiff.mp hij]
  · rw [antiDiagJ_apply]; simp only [hi, show i.1 + j.1 ≠ 2 * n - 1 by omega, ↓reduceIte]
    rw [Finset.sum_eq_zero fun r _ ↦ by rw [hh _ j]; simp only [r.2, hj, ↓reduceDIte, mul_zero],
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hh _ i]; simp only [show (⟨n + r.1, by omega⟩ : Fin (2 * n)).rev.1 < n by
          simp [Fin.val_rev]; omega, hi, ↓reduceDIte, zero_mul], add_zero]

private lemma sp_parabolic_lowerRight_eq (F : Type*) [Field F] {n : ℕ}
    {h : GL (Fin (2 * n)) F} (hh : h ∈ antiDiagSymplectic F n)
    (hp : h ∈ twoBlockParabolicFin F n (by omega : n ≤ 2 * n)) (g₁ g₂ : GL (Fin n) F)
    (hg₁ : ∀ i j : Fin n, g₁.val i j = h.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    (hg₂ : ∀ i j : Fin n, g₂.val i j = h.val ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩) :
    g₂ = antiDiagInvTranspose g₁ := by
  have h1 : g₁.valᵀ * antiDiagMat F n * g₂.val = antiDiagMat F n → g₂ = antiDiagInvTranspose g₁ :=
    fun hEq ↦ Units.ext <| by
      rw [coe_antiDiagInvTranspose]
      calc g₂.val = (antiDiagMat F n * antiDiagMat F n) * g₂.val := by
              rw [antiDiagMat_mul_self, Matrix.one_mul]
        _ = antiDiagMat F n * ((g₁.val * g₁.inv)ᵀ * (antiDiagMat F n * g₂.val)) := by
              rw [g₁.val_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = antiDiagMat F n * g₁.invᵀ * (g₁.valᵀ * antiDiagMat F n * g₂.val) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = antiDiagMat F n * g₁.invᵀ * antiDiagMat F n := by rw [hEq]
  apply h1; ext i j
  have hsp := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) F ↦
    M ⟨i.1, by omega⟩ ⟨n + j.1, by omega⟩) ((mem_antiDiagSymplectic_iff F).mp hh)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul_antiDiagJ] at hsp
  have hsplit : ∑ k : Fin (2 * n),
      h.val k.rev ⟨i.1, by omega⟩ * (if k.rev.1 < n then 1 else -1) *
        h.val k ⟨n + j.1, by omega⟩ = (g₁.valᵀ * antiDiagMat F n * g₂.val) i j := by
    rw [sum_split_two_mul, Finset.sum_eq_zero fun r _ ↦ by
      have hz := (mem_twoBlockParabolicFin_iff (by omega)).mp hp
        (⟨r.1, by omega⟩ : Fin (2 * n)).rev ⟨i.1, by omega⟩ (by simp [Fin.val_rev]; omega) i.2
      simp [hz], zero_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k.rev
      (fun r _ hrk ↦ by
        rw [antiDiagMat_apply]
        simp [show r.rev ≠ k from fun h0 ↦ hrk (by rw [← h0, Fin.rev_rev])])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0), Matrix.transpose_apply, antiDiagMat_apply]
    have hkeq : (⟨n + k.1, by omega⟩ : Fin (2 * n)).rev = ⟨k.rev.1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hg₁, hg₂, hkeq]; simp only [k.rev.2, Fin.rev_rev, ↓reduceIte, mul_one]
  rw [hsplit] at hsp; rw [hsp, antiDiagJ_apply, antiDiagMat_apply]
  have hiff : i.rev = j ↔ i.1 + (n + j.1) = 2 * n - 1 := by rw [Fin.ext_iff, Fin.val_rev]; omega
  by_cases hij : i.rev = j
  · simp [hij, hiff.mp hij, i.2]
  · simp [hij, show i.1 + (n + j.1) ≠ 2 * n - 1 from mt hiff.mpr hij]

/-- **Siegel stabilizer Levi image (`prp:odd-closed-orbit-period`)**: the Levi projection of
$P_{n,n+1}(F) \cap \mathrm{Sp}_{2n}(F)$ in $\mathrm{GL}_n(F) \times \mathrm{GL}_{n+1}(F)$ is
$\{(g, \mathrm{diag}(g^\#, 1)) \mid g \in \mathrm{GL}_n(F)\}$. -/
theorem siegelStabilizer_leviProj_range (F : Type*) [Field F] (n : ℕ) :
    let e : GL (Fin (2 * n + 1)) F ≃* GL (Fin (n + (n + 1))) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = n + (n + 1))) F
    (twoBlockLeviProj F n (n + 1)) ''
        {p : twoBlockParabolic F n (n + 1) | p.1 ∈ (antiDiagSymplecticOdd F n).map e.toMonoidHom} =
      Set.range fun g : GL (Fin n) F ↦ (g, embedUpperLeft n (antiDiagInvTranspose g)) := by
  intro e; ext ⟨g₁, g₂⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range,
    Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨p, ⟨_, ⟨h, hh, rfl⟩, hp_eq⟩, hproj⟩; refine ⟨g₁, Prod.ext rfl ?_⟩
    have hp_val : ∀ a b : Fin (2 * n + 1), p.1.val ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        (embedUpperLeft (2 * n) h).val a b := fun a b ↦ by rw [← hp_eq, reindexGL_val]
    have hhP : h ∈ twoBlockParabolicFin F n (by omega : n ≤ 2 * n) := by
      rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
      have h0 := (mem_twoBlockParabolic_iff.mp p.2).1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj
      rw [hp_val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, embedUpperLeft_val] at h0
      simpa [i.2, j.2] using h0
    have hg₁ : ∀ i j : Fin n, g₁.val i j = h.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := fun i j ↦ by
      have h0 := congrArg (fun x : GL (Fin n) F × GL (Fin (n + 1)) F ↦ x.1.val i j) hproj
      rw [twoBlockLeviProj_fst_apply] at h0
      rw [← h0, show Fin.castAdd (n + 1) i = ⟨i.1, by omega⟩ from rfl,
        show Fin.castAdd (n + 1) j = ⟨j.1, by omega⟩ from rfl,
        hp_val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, embedUpperLeft_val]
      simp [show i.1 < 2 * n by omega, show j.1 < 2 * n by omega]
    have hg₂_entry : ∀ i j : Fin (n + 1), g₂.val i j =
        (embedUpperLeft (2 * n) h).val ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩ := fun i j ↦ by
      have h0 := congrArg (fun x : GL (Fin n) F × GL (Fin (n + 1)) F ↦ x.2.val i j) hproj
      rw [twoBlockLeviProj_snd_apply] at h0
      rw [← h0, show Fin.natAdd n i = ⟨n + i.1, by omega⟩ from rfl,
        show Fin.natAdd n j = ⟨n + j.1, by omega⟩ from rfl]
      exact hp_val ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩
    let g₂0 : GL (Fin n) F :=
      { val := g₂.val.submatrix Fin.castSucc Fin.castSucc
        inv := g₂.inv.submatrix Fin.castSucc Fin.castSucc
        val_inv := by
          ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          have h1 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) F ↦
            M i.castSucc j.castSucc) g₂.val_inv
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, hg₂_entry,
            embedUpperLeft_val] at h1
          simp only [Fin.val_castSucc, Fin.val_last, show n + i.1 < 2 * n by omega,
            show ¬ n + n < 2 * n by omega, ↓reduceDIte, zero_mul, add_zero] at h1
          simpa [Fin.ext_iff] using h1
        inv_val := by
          ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          have h1 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) F ↦
            M i.castSucc j.castSucc) g₂.inv_val
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at h1
          have hlast : g₂.val (Fin.last n) j.castSucc = 0 := by
            rw [hg₂_entry, embedUpperLeft_val]
            simp [show ¬ n + n < 2 * n by omega, show n + j.1 < 2 * n by omega]
          rw [hlast, mul_zero, add_zero] at h1; simpa [Fin.ext_iff] using h1 }
    have hg₂0_eq : g₂0 = antiDiagInvTranspose g₁ :=
      sp_parabolic_lowerRight_eq F hh hhP g₁ g₂0 hg₁ fun i j ↦ by
        change g₂.val i.castSucc j.castSucc = _; rw [hg₂_entry, embedUpperLeft_val]
        simp [show n + i.1 < 2 * n by omega, show n + j.1 < 2 * n by omega]
    apply Units.ext; ext i j; rw [embedUpperLeft_val, hg₂_entry, embedUpperLeft_val]
    by_cases h : i.1 < n ∧ j.1 < n
    · rcases h with ⟨hi, hj⟩
      have h0 := congrArg (fun M : GL (Fin n) F ↦ M.val ⟨i.1, hi⟩ ⟨j.1, hj⟩) hg₂0_eq
      change g₂.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = _ at h0
      rw [hg₂_entry, embedUpperLeft_val] at h0
      simp only [hi, hj, show n + i.1 < 2 * n by omega, show n + j.1 < 2 * n by omega,
        ↓reduceDIte] at h0 ⊢; exact h0.symm
    · by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · exact absurd ⟨hi, hj⟩ h
      all_goals simp [hi, hj, show n + i.1 < 2 * n ↔ i.1 < n by omega,
        show n + j.1 < 2 * n ↔ j.1 < n by omega]
  · rintro ⟨g, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    let h : GL (Fin (2 * n)) F := (Equiv.reindexGL (finCongr (by omega : n + n = 2 * n)) F)
      (embedBlockDiag n n (g, antiDiagInvTranspose g))
    have hpP : e (embedUpperLeft (2 * n) h) ∈ twoBlockParabolic F n (n + 1) := by
      rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      rw [reindexGL_val, embedUpperLeft_val]
      by_cases hi2 : i.1 < 2 * n
      · simp only [hi2, show j.1 < 2 * n by omega, ↓reduceDIte]
        rw [reindexGL_val, embedBlockDiag_apply]; simp [show ¬ i.1 < n by omega, hj]
      · simp [hi2, show j.1 < 2 * n by omega]
    refine ⟨⟨e (embedUpperLeft (2 * n) h), hpP⟩,
      ⟨embedUpperLeft (2 * n) h, ⟨h, embedBlockDiag_antiDiagInvTranspose_mem_sp F g, rfl⟩, rfl⟩, ?_⟩
    apply Prod.ext <;> apply Units.ext <;> ext i j
    · rw [twoBlockLeviProj_fst_apply, reindexGL_val, embedUpperLeft_val]
      simp only [Fin.val_castAdd, show i.1 < 2 * n by omega, show j.1 < 2 * n by omega, ↓reduceDIte]
      rw [reindexGL_val, embedBlockDiag_apply]; simp [i.2, j.2]
    · rw [twoBlockLeviProj_snd_apply, reindexGL_val, embedUpperLeft_val, embedUpperLeft_val]
      by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · simp only [Fin.val_natAdd, hi, hj, show n + i.1 < 2 * n by omega,
          show n + j.1 < 2 * n by omega, ↓reduceDIte]
        rw [reindexGL_val, embedBlockDiag_apply]
        simp [show ¬ n + i.1 < n by omega, show ¬ n + j.1 < n by omega]
      all_goals simp [hi, hj, show n + i.1 < 2 * n ↔ i.1 < n by omega,
        show n + j.1 < 2 * n ↔ j.1 < n by omega]

/-- **Even closed-orbit stabilizer Levi image (`prp:even-closed-orbit-period`)**: for $n \ge 1$,
the Levi projection of $P_{n,n}(F) \cap P(\mathrm{Sp}_{2n}(F))$ in
$\mathrm{GL}_n(F) \times \mathrm{GL}_n(F)$ is $\{(q^\#, q) \mid q \in Q_n(F)\}$. -/
theorem evenClosedOrbitStab_leviProj_range (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    let e : GL (Fin (2 * n)) F ≃* GL (Fin (n + n)) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n = n + n)) F
    (twoBlockLeviProj F n n) ''
        {p : twoBlockParabolic F n n | p.1 ∈ (symplecticMirabolic F n).map e.toMonoidHom} =
      {x : GL (Fin n) F × GL (Fin n) F |
        x.2 ∈ mirabolicSubgroup F n ∧ x.1 = antiDiagInvTranspose x.2} := by
  intro e; ext ⟨g₁, g₂⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨p, ⟨h, ⟨hhSp, hhfix⟩, hp_eq⟩, hproj⟩
    have hp_val : ∀ a b : Fin (2 * n), p.1.val ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = h.val a b :=
      fun a b ↦ by rw [← hp_eq, reindexGL_val]
    have hhP : h ∈ twoBlockParabolicFin F n (by omega : n ≤ 2 * n) := by
      rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
      exact (hp_val _ _) ▸ (mem_twoBlockParabolic_iff.mp p.2).1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        hi hj
    have hg₁ : ∀ i j : Fin n, g₁.val i j = h.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := fun i j ↦ by
      have h0 := congrArg (fun x : GL (Fin n) F × GL (Fin n) F ↦ x.1.val i j) hproj
      rw [twoBlockLeviProj_fst_apply] at h0; rw [← h0]; exact hp_val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    have hg₂ : ∀ i j : Fin n, g₂.val i j = h.val ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩ :=
      fun i j ↦ by
        have h0 := congrArg (fun x : GL (Fin n) F × GL (Fin n) F ↦ x.2.val i j) hproj
        rw [twoBlockLeviProj_snd_apply] at h0; rw [← h0]
        exact hp_val ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩
    have hg₁_eq : g₁ = antiDiagInvTranspose g₂ := by
      rw [sp_parabolic_lowerRight_eq F hhSp hhP g₁ g₂ hg₁ hg₂, antiDiagInvTranspose_involutive]
    refine ⟨?_, hg₁_eq⟩
    rw [mem_mirabolicSubgroup_iff_dual_fixes_e1 F (by omega : 0 < n), ← hg₁_eq]
    ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, hg₁]
    have h0 := congrFun (hhfix (by omega : 0 < 2 * n)) ⟨i.1, by omega⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h0
    simpa [Pi.single_apply, Fin.ext_iff] using h0
  · rintro ⟨hq, rfl⟩
    let g := antiDiagInvTranspose g₂
    let h : GL (Fin (2 * n)) F := (Equiv.reindexGL (finCongr (by omega : n + n = 2 * n)) F)
      (embedBlockDiag n n (g, g₂))
    have hhSp : h ∈ antiDiagSymplectic F n := by
      have h1 : g₂ = antiDiagInvTranspose g := (antiDiagInvTranspose_involutive g₂).symm
      rw [show h = (Equiv.reindexGL (finCongr (by omega : n + n = 2 * n)) F)
        (embedBlockDiag n n (g, antiDiagInvTranspose g)) by rw [← h1]]
      exact embedBlockDiag_antiDiagInvTranspose_mem_sp F g
    have hhfix : h ∈ symplecticMirabolic F n := ⟨hhSp, fun _ ↦ by
      have hgfix := (mem_mirabolicSubgroup_iff_dual_fixes_e1 F (by omega : 0 < n)).mp hq
      ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, reindexGL_val, embedBlockDiag_apply]
      by_cases hi : i.1 < n
      · simp only [hi, show 0 < n by omega, ↓reduceDIte]
        have h0 := congrFun hgfix ⟨i.1, hi⟩; rw [Matrix.mulVec_single_one, Matrix.col_apply] at h0
        simpa [g, Pi.single_apply, Fin.ext_iff] using h0
      · simp [hi, show 0 < n by omega, Fin.ext_iff, show i.1 ≠ 0 by omega]⟩
    have heh : e h = embedBlockDiag n n (g, g₂) :=
      Units.ext (by ext i j; rw [reindexGL_val, reindexGL_val])
    have hpP : e h ∈ twoBlockParabolic F n n := by
      rw [heh, mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      rw [embedBlockDiag_apply]; simp [show ¬ i.1 < n by omega, hj]
    refine ⟨⟨e h, hpP⟩, ⟨h, hhfix, rfl⟩, ?_⟩
    apply Prod.ext <;> apply Units.ext <;> ext i j
    · change (e h).val (Fin.castAdd n i) (Fin.castAdd n j) = g.val i j
      rw [heh, embedBlockDiag_apply]; simp [i.2, j.2]
    · change (e h).val (Fin.natAdd n i) (Fin.natAdd n j) = g₂.val i j
      rw [heh, embedBlockDiag_apply]; simp

end ClosedOrbitLevi

end PadicGL
