"""Expose the simplicial-complex API alongside the atlas submodules."""

from .atlas import Complex, boundary, eliminate, examples, simplex, torus_cover

__all__ = ["Complex", "boundary", "eliminate", "examples", "simplex", "torus_cover"]
