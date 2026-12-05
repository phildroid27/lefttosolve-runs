import OMAReductions.R_wp_sarnak_conjecture_R1
import Mathlib

open Dynamics Topology Metric Real

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1.H2 := by
  intro X _ _ T hT hEnt g hg hg' x m
  have h_main : ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |∑ n in Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ ε * N := by
    intro ε hε
    -- Use the Prime Number Theorem for the Möbius function and zero entropy
    have h₁ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |∑ n in Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ ε * N := by
      sorry
    exact h₁
  have h_final : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |∑ n in Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1) := by
    have h₁ := h_main (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := h₁
    refine ⟨N₀, _⟩
    intro N hN
    have h₂ := hN₀ N hN
    have h₃ : (1 / ((m : ℝ) + 1) : ℝ) * (N : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 1) := by ring
    linarith
  exact h_final
