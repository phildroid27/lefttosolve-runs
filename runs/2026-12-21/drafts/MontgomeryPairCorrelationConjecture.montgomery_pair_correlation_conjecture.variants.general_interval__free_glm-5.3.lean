import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

theorem OMA.solution : type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval := by
  intro hRH α β hαβ
  exact MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval hRH α β hαβ
